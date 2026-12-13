#include <algorithm>
#include <array>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

using Cell = std::pair<int, int>;
using Board = std::vector<Cell>;

template <int W>
struct Bitset {
  std::array<uint64_t, W> w{};

  void setBit(int i) { w[i >> 6] |= 1ULL << (i & 63); }
  void clearBit(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }

  bool any() const {
    uint64_t acc = 0;
    for (int k = 0; k < W; ++k) acc |= w[k];
    return acc != 0;
  }

  bool none() const { return !any(); }

  int popcount() const {
    int c = 0;
    for (int k = 0; k < W; ++k) c += __builtin_popcountll(w[k]);
    return c;
  }

  int firstBit() const {
    for (int k = 0; k < W; ++k) {
      if (w[k]) return (k << 6) + __builtin_ctzll(w[k]);
    }
    return -1;
  }

  Bitset operator&(const Bitset& o) const {
    Bitset r;
    for (int k = 0; k < W; ++k) r.w[k] = w[k] & o.w[k];
    return r;
  }

  Bitset andNot(const Bitset& o) const {
    Bitset r;
    for (int k = 0; k < W; ++k) r.w[k] = w[k] & ~o.w[k];
    return r;
  }

  bool intersects(const Bitset& o) const {
    for (int k = 0; k < W; ++k) {
      if (w[k] & o.w[k]) return true;
    }
    return false;
  }
};

struct SegMask144 {
  std::array<uint64_t, 2> w{};
  void setBit(int i) { w[i >> 6] |= 1ULL << (i & 63); }
  void clearBit(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
};

struct NormalD4Walled {
  int n;
  unsigned full;
  unsigned rowMask[12];
  int pos[12];
  std::vector<Board> out;

  static uint64_t packSol(const int* arr, int n) {
    uint64_t v = 0;
    for (int r = 0; r < n; ++r) v |= static_cast<uint64_t>(arr[r]) << (r * 4);
    return v;
  }

  static bool lexLess(const int* a, const int* b, int n) {
    for (int i = 0; i < n; ++i) {
      if (a[i] != b[i]) return a[i] < b[i];
    }
    return false;
  }

  void emitBoard(const int* arr) {
    Board b;
    b.reserve(n);
    for (int r = 0; r < n; ++r) b.emplace_back(r, arr[r]);
    out.push_back(std::move(b));
  }

  void emitOrbitIfCanonical() {
    int inv[12];
    for (int r = 0; r < n; ++r) inv[pos[r]] = r;

    int syms[7][12];
    for (int i = 0; i < n; ++i) {
      int ri = n - 1 - i;
      syms[0][i] = n - 1 - pos[i];
      syms[1][i] = pos[ri];
      syms[2][i] = n - 1 - pos[ri];
      syms[3][i] = inv[i];
      syms[4][i] = n - 1 - inv[ri];
      syms[5][i] = n - 1 - inv[i];
      syms[6][i] = inv[ri];
    }

    for (int t = 0; t < 7; ++t) {
      if (lexLess(syms[t], pos, n)) return;
    }

    uint64_t seen[8];
    seen[0] = packSol(pos, n);
    int seenCnt = 1;
    emitBoard(pos);

    for (int t = 0; t < 7; ++t) {
      uint64_t sp = packSol(syms[t], n);
      bool dup = false;
      for (int u = 0; u < seenCnt; ++u) {
        if (seen[u] == sp) {
          dup = true;
          break;
        }
      }
      if (!dup) {
        seen[seenCnt++] = sp;
        emitBoard(syms[t]);
      }
    }
  }

  void dfs(int r, unsigned cols, unsigned a, unsigned b) {
    unsigned av = rowMask[r] & ~(cols | a | b);
    if (r == n - 2) {
      while (av) {
        unsigned bit = av & -av;
        av ^= bit;
        unsigned avLast = rowMask[r + 1] & ~((cols | bit) | ((a | bit) << 1) | ((b | bit) >> 1));
        if (avLast) {
          pos[r] = __builtin_ctz(bit);
          pos[r + 1] = __builtin_ctz(avLast);
          emitOrbitIfCanonical();
        }
      }
      return;
    }
    while (av) {
      unsigned bit = av & -av;
      av ^= bit;
      pos[r] = __builtin_ctz(bit);
      dfs(r + 1, cols | bit, (a | bit) << 1, (b | bit) >> 1);
    }
  }

  std::vector<Board> solve() {
    full = (1u << n) - 1;
    const int h = n / 2;
    const unsigned borderCols = 1u | (1u << (n - 1));

    for (int c0 = 0; c0 < h; ++c0) {
      for (int r = 1; r < n - 1; ++r) {
        if (c0 > 0 && (r < c0 || r > n - 1 - c0)) {
          rowMask[r] = full & ~borderCols;
        } else {
          rowMask[r] = full;
        }
      }
      unsigned lowMask = (1u << c0) - 1;
      unsigned highMask = (1u << (n - c0)) - 1;
      rowMask[n - 1] = highMask & ~lowMask;

      unsigned bit0 = 1u << c0;
      pos[0] = c0;
      dfs(1, bit0, bit0 << 1, bit0 >> 1);
    }
    return std::move(out);
  }
};

struct CompFlatResult {
  std::vector<Cell> cells;
  int queenCount = 0;
  std::vector<uint8_t> flatBest;
};

template <int W>
struct CompSolver {
  int numCells;
  std::vector<Cell> cells;
  std::vector<std::array<int, 4>> cellSegs;
  std::vector<Bitset<W>> conflict;
  std::vector<Bitset<W>> attack;
  std::array<std::vector<Bitset<W>>, 4> segMasks;
  std::array<int, 4> numSegs{};

  int bestCount = 0;
  // Buffer flat 1-byte per ratu untuk menghindari ribuan alokasi std::vector<int> selama search.
  std::vector<uint8_t> flatBest;
  std::vector<uint8_t> cur;

  int improveOneToTwo(const Bitset<W>& all, std::vector<int>& chosen) const {
    bool improved = true;
    while (improved) {
      improved = false;
      Bitset<W> covered;
      for (int u : chosen) {
        for (int k = 0; k < W; ++k) covered.w[k] |= attack[u].w[k];
      }
      // Pertama, isi semua sel bebas yang tersisa.
      Bitset<W> free = all.andNot(covered);
      while (free.any()) {
        int u = free.firstBit();
        chosen.push_back(u);
        free = free.andNot(attack[u]);
        improved = true;
      }
      if (improved) continue;

      // Coba lepas 1 ratu terpilih dan tambahkan 2 sel bebas yang tidak saling serang.
      for (size_t idx = 0; idx < chosen.size(); ++idx) {
        Bitset<W> otherCov;
        for (size_t j = 0; j < chosen.size(); ++j) {
          if (j == idx) continue;
          int v = chosen[j];
          for (int k = 0; k < W; ++k) otherCov.w[k] |= attack[v].w[k];
        }
        Bitset<W> cand = all.andNot(otherCov);
        if (cand.popcount() < 2) continue;
        // Cek apakah cand memiliki dua sel yang tidak saling serang.
        int u1 = -1, u2 = -1;
        for (int k = 0; k < W && u1 < 0; ++k) {
          uint64_t m = cand.w[k];
          while (m) {
            uint64_t bit = m & -m;
            m ^= bit;
            int a = (k << 6) + __builtin_ctzll(bit);
            Bitset<W> rem = cand.andNot(attack[a]);
            if (rem.any()) {
              u1 = a;
              u2 = rem.firstBit();
              break;
            }
          }
        }
        if (u1 >= 0) {
          chosen[idx] = u1;
          chosen.push_back(u2);
          improved = true;
          break;
        }
      }
    }
    return static_cast<int>(chosen.size());
  }

  int greedyLowerBound(const Bitset<W>& all) const {
    int best = 0;
    for (int mode = 0; mode < 4; ++mode) {
      Bitset<W> alive = all;
      std::vector<int> chosen;
      while (alive.any()) {
        int bestU = -1;
        if (mode == 2) {
          // Mode 2: pilih sel dari segmen aktif terkecil (MRV), tie-break derajat konflik terkecil.
          int bestSegPop = numCells + 1;
          Bitset<W> bestSegInter;
          for (int d = 0; d < 4; ++d) {
            for (int s = 0; s < numSegs[d]; ++s) {
              Bitset<W> inter = alive & segMasks[d][s];
              int pop = inter.popcount();
              if (pop > 0 && pop < bestSegPop) {
                bestSegPop = pop;
                bestSegInter = inter;
                if (pop == 1) break;
              }
            }
            if (bestSegPop == 1) break;
          }
          int bestDeg = numCells + 1;
          for (int k = 0; k < W; ++k) {
            uint64_t m = bestSegInter.w[k];
            while (m) {
              uint64_t bit = m & -m;
              m ^= bit;
              int u = (k << 6) + __builtin_ctzll(bit);
              int deg = (alive & conflict[u]).popcount();
              if (deg < bestDeg) {
                bestDeg = deg;
                bestU = u;
              }
            }
          }
        } else {
          int bestScore = 1000000000;
          for (int k = 0; k < W; ++k) {
            uint64_t m = alive.w[k];
            while (m) {
              uint64_t bit = m & -m;
              m ^= bit;
              int u = (k << 6) + __builtin_ctzll(bit);
              int deg = (alive & conflict[u]).popcount();
              int score = (mode == 1)
                              ? (deg * 4 +
                                 (alive & segMasks[0][cellSegs[u][0]]).popcount() +
                                 (alive & segMasks[1][cellSegs[u][1]]).popcount())
                              : deg;
              if (mode == 3 ? (score <= bestScore) : (score < bestScore)) {
                bestScore = score;
                bestU = u;
                if (bestScore == 0 && mode != 3) break;
              }
            }
            if (bestScore == 0 && mode != 3) break;
          }
        }
        chosen.push_back(bestU);
        alive = alive.andNot(attack[bestU]);
      }
      int improved = improveOneToTwo(all, chosen);
      if (improved > best) best = improved;
    }
    return best;
  }

  // Greedy Clique Cover: tiap segmen membentuk clique di graf konflik, sehingga jumlah segmen
  // yang menutupi semua sel hidup menjadi batas atas ketat jumlah ratu tambahan.
  bool cliqueCoverAtLeast(Bitset<W> uncovered, int need) const {
    int cliques = 0;
    while (uncovered.any()) {
      if (++cliques >= need) return true;
      int u = uncovered.firstBit();
      int bestD = 0;
      int bestCov = -1;
      for (int d = 0; d < 4; ++d) {
        int cov = (uncovered & segMasks[d][cellSegs[u][d]]).popcount();
        if (cov > bestCov) {
          bestCov = cov;
          bestD = d;
        }
      }
      uncovered = uncovered.andNot(segMasks[bestD][cellSegs[u][bestD]]);
    }
    return false;
  }

  // Cek bipartite matching Kuhn pada segmen baris vs kolom aktif (dirA=0, dirB=1)
  // atau segmen diagonal (dirA=2, dirB=3). Mengembalikan true jika ukuran matching >= need.
  bool matchingAtLeast(
      const Bitset<W>& alive,
      const SegMask144& activeA,
      int dirA,
      int dirB,
      int maxSegB,
      int need) const {
    if (need <= 0) return true;
    int numA = 0;
    SegMask144 adj[128];
    int matchB[128];
    for (int b = 0; b < maxSegB; ++b) matchB[b] = -1;

    int matched = 0;
    int unmatched[128];
    int numUnmatched = 0;

    for (int word = 0; word < 2; ++word) {
      uint64_t mask = activeA.w[word];
      while (mask) {
        uint64_t bit = mask & -mask;
        mask ^= bit;
        int s = (word << 6) + __builtin_ctzll(bit);
        Bitset<W> inter = alive & segMasks[dirA][s];
        if (inter.none()) continue;
        SegMask144 rowAdj;
        int greedB = -1;
        for (int k = 0; k < W; ++k) {
          uint64_t im = inter.w[k];
          while (im) {
            uint64_t ib = im & -im;
            im ^= ib;
            int u = (k << 6) + __builtin_ctzll(ib);
            int b = cellSegs[u][dirB];
            rowAdj.setBit(b);
            if (greedB < 0 && matchB[b] < 0) greedB = b;
          }
        }
        int idx = numA++;
        adj[idx] = rowAdj;
        if (greedB >= 0) {
          matchB[greedB] = idx;
          if (++matched >= need) return true;
        } else {
          unmatched[numUnmatched++] = idx;
        }
      }
    }

    if (matched + numUnmatched < need) return false;

    auto aug = [&](auto& self, int u, SegMask144& vis) -> bool {
      for (int word = 0; word < 2; ++word) {
        uint64_t m = adj[u].w[word] & ~vis.w[word];
        while (m) {
          uint64_t bit = m & -m;
          m ^= bit;
          int b = (word << 6) + __builtin_ctzll(bit);
          vis.setBit(b);
          if (matchB[b] < 0 || self(self, matchB[b], vis)) {
            matchB[b] = u;
            return true;
          }
        }
      }
      return false;
    };

    for (int i = 0; i < numUnmatched; ++i) {
      SegMask144 vis;
      if (aug(aug, unmatched[i], vis)) {
        if (++matched >= need) return true;
      }
      if (matched + (numUnmatched - 1 - i) < need) return false;
    }
    return matched >= need;
  }

  void dfs(Bitset<W> alive, int curCnt, std::array<SegMask144, 4> activeSegs) {
    const size_t entryCurSize = cur.size();

    // Loop iteratif untuk forced isolated cells dan forced unit-propagation segments.
    while (true) {
      int alivePop = alive.popcount();
      if (curCnt + alivePop < bestCount) {
        cur.resize(entryCurSize);
        return;
      }
      if (alivePop == 0) {
        if (curCnt > bestCount) {
          bestCount = curCnt;
          flatBest.clear();
          flatBest.insert(flatBest.end(), cur.begin(), cur.end());
        } else if (curCnt == bestCount) {
          flatBest.insert(flatBest.end(), cur.begin(), cur.end());
        }
        cur.resize(entryCurSize);
        return;
      }

      int bestD = -1;
      int bestS = -1;
      int bestPop = numCells + 1;
      Bitset<W> bestInter;
      int activeDirCounts[4] = {0, 0, 0, 0};

      // Arah 0 juga sekaligus mendeteksi dan mengunci sel terisolasi dalam satu lintasan.
      {
        int dirActive = 0;
        for (int word = 0; word < 2; ++word) {
          uint64_t mask = activeSegs[0].w[word];
          while (mask) {
            uint64_t bit = mask & -mask;
            mask ^= bit;
            int s = (word << 6) + __builtin_ctzll(bit);
            Bitset<W> inter = alive & segMasks[0][s];
            int pop = inter.popcount();
            if (pop == 0) {
              activeSegs[0].clearBit(s);
              continue;
            }
            if (pop == 1) {
              int u = inter.firstBit();
              if (!alive.intersects(conflict[u])) {
                cur.push_back(static_cast<uint8_t>(u));
                alive.clearBit(u);
                activeSegs[0].clearBit(s);
                ++curCnt;
                --alivePop;
                continue;
              }
            }
            ++dirActive;
            if (pop < bestPop) {
              bestPop = pop;
              bestD = 0;
              bestS = s;
              bestInter = inter;
            }
          }
        }
        if (curCnt + dirActive < bestCount) {
          cur.resize(entryCurSize);
          return;
        }
        activeDirCounts[0] = dirActive;
      }

      if (alivePop == 0) continue;

      for (int d = 1; d < 4; ++d) {
        int dirActive = 0;
        for (int word = 0; word < 2; ++word) {
          uint64_t mask = activeSegs[d].w[word];
          while (mask) {
            uint64_t bit = mask & -mask;
            mask ^= bit;
            int s = (word << 6) + __builtin_ctzll(bit);
            Bitset<W> inter = alive & segMasks[d][s];
            int pop = inter.popcount();
            if (pop == 0) {
              activeSegs[d].clearBit(s);
              continue;
            }
            ++dirActive;
            if (pop < bestPop) {
              bestPop = pop;
              bestD = d;
              bestS = s;
              bestInter = inter;
            }
          }
        }
        if (curCnt + dirActive < bestCount) {
          cur.resize(entryCurSize);
          return;
        }
        activeDirCounts[d] = dirActive;
      }

      // Jika segmen MRV punya 1 sel dan mengosongkannya mustahil mencapai bestCount -> unit propagation iteratif!
      if (bestPop == 1 && curCnt + activeDirCounts[bestD] - 1 < bestCount) {
        int u = bestInter.firstBit();
        cur.push_back(static_cast<uint8_t>(u));
        alive = alive.andNot(attack[u]);
        ++curCnt;
        continue;
      }

      int need = bestCount - curCnt;
      if (bestPop > 1 && need >= 3) {
        if (!cliqueCoverAtLeast(alive, need)) {
          cur.resize(entryCurSize);
          return;
        }
        if (!matchingAtLeast(alive, activeSegs[0], 0, 1, numSegs[1], need)) {
          cur.resize(entryCurSize);
          return;
        }
        if (!matchingAtLeast(alive, activeSegs[2], 2, 3, numSegs[3], need)) {
          cur.resize(entryCurSize);
          return;
        }
      }

      if (bestPop == 1) {
        int u = bestInter.firstBit();
        cur.push_back(static_cast<uint8_t>(u));
        dfs(alive.andNot(attack[u]), curCnt + 1, activeSegs);
        cur.pop_back();
      } else {
        // Urutkan kandidat berdasarkan konflik paling sedikit di alive agar papan optimal cepat ditemukan.
        std::pair<int, int> cands[16];
        int numCands = 0;
        for (int k = 0; k < W; ++k) {
          uint64_t m = bestInter.w[k];
          while (m) {
            uint64_t bit = m & -m;
            m ^= bit;
            int u = (k << 6) + __builtin_ctzll(bit);
            int deg = (alive & conflict[u]).popcount();
            cands[numCands++] = {deg, u};
          }
        }
        std::sort(cands, cands + numCands);
        for (int i = 0; i < numCands; ++i) {
          int u = cands[i].second;
          cur.push_back(static_cast<uint8_t>(u));
          dfs(alive.andNot(attack[u]), curCnt + 1, activeSegs);
          cur.pop_back();
        }
      }

      // Cabang kosongkan segmen (bestD, bestS) hanya dicoba jika sisa segmen di bestD masih bisa mencapai bestCount.
      if (curCnt + activeDirCounts[bestD] - 1 >= bestCount) {
        activeSegs[bestD].clearBit(bestS);
        dfs(alive.andNot(bestInter), curCnt, activeSegs);
      }

      cur.resize(entryCurSize);
      return;
    }
  }

  CompFlatResult run() {
    Bitset<W> all;
    for (int i = 0; i < numCells; ++i) all.setBit(i);

    std::array<SegMask144, 4> activeSegs{};
    for (int d = 0; d < 4; ++d) {
      for (int s = 0; s < numSegs[d]; ++s) activeSegs[d].setBit(s);
    }

    bestCount = greedyLowerBound(all);
    dfs(all, 0, activeSegs);

    CompFlatResult res;
    res.cells = std::move(cells);
    res.queenCount = bestCount;
    res.flatBest = std::move(flatBest);
    return res;
  }
};

struct DSU {
  std::vector<int> p;
  explicit DSU(int n) : p(n) {
    for (int i = 0; i < n; ++i) p[i] = i;
  }
  int find(int x) {
    while (p[x] != x) {
      p[x] = p[p[x]];
      x = p[x];
    }
    return x;
  }
  void unite(int a, int b) {
    a = find(a);
    b = find(b);
    if (a != b) p[b] = a;
  }
};

template <int W>
CompFlatResult solveComponent(
    std::vector<Cell> compCells,
    std::vector<std::array<int, 4>> compSegIds,
    const std::array<int, 4>& numCompSegs) {
  CompSolver<W> solver;
  solver.numCells = static_cast<int>(compCells.size());
  solver.cells = std::move(compCells);
  solver.cellSegs = std::move(compSegIds);
  solver.numSegs = numCompSegs;

  for (int d = 0; d < 4; ++d) {
    solver.segMasks[d].resize(numCompSegs[d]);
  }
  for (int u = 0; u < solver.numCells; ++u) {
    for (int d = 0; d < 4; ++d) {
      solver.segMasks[d][solver.cellSegs[u][d]].setBit(u);
    }
  }

  solver.conflict.resize(solver.numCells);
  solver.attack.resize(solver.numCells);
  for (int u = 0; u < solver.numCells; ++u) {
    Bitset<W> att;
    for (int d = 0; d < 4; ++d) {
      const auto& sm = solver.segMasks[d][solver.cellSegs[u][d]];
      for (int k = 0; k < W; ++k) att.w[k] |= sm.w[k];
    }
    solver.attack[u] = att;
    att.clearBit(u);
    solver.conflict[u] = att;
  }

  return solver.run();
}

}

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  if (n <= 0) return {};

  int wallCount = 0;
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == 'W') ++wallCount;
    }
  }

  if (wallCount == 0 && n >= 4) {
    NormalD4Walled ns;
    ns.n = n;
    return ns.solve();
  }

  std::vector<Cell> freeCells;
  freeCells.reserve(n * n - wallCount);
  std::vector<int> cellId(n * n, -1);
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] != 'W') {
        cellId[r * n + c] = static_cast<int>(freeCells.size());
        freeCells.emplace_back(r, c);
      }
    }
  }

  const int F = static_cast<int>(freeCells.size());
  if (F == 0) return {{}};

  const int dr[4] = {0, 1, 1, 1};
  const int dc[4] = {1, 0, 1, -1};
  std::vector<std::array<int, 4>> segId(F);
  std::array<int, 4> dirSegCount{0, 0, 0, 0};

  DSU dsu(F);
  for (int d = 0; d < 4; ++d) {
    for (int r = 0; r < n; ++r) {
      for (int c = 0; c < n; ++c) {
        int u = cellId[r * n + c];
        if (u < 0) continue;
        int pr = r - dr[d];
        int pc = c - dc[d];
        if (pr >= 0 && pr < n && pc >= 0 && pc < n && cellId[pr * n + pc] >= 0) {
          int pu = cellId[pr * n + pc];
          segId[u][d] = segId[pu][d];
          dsu.unite(u, pu);
        } else {
          segId[u][d] = dirSegCount[d]++;
        }
      }
    }
  }

  std::vector<int> compMap(F, -1);
  std::vector<std::vector<int>> comps;
  for (int u = 0; u < F; ++u) {
    int root = dsu.find(u);
    if (compMap[root] < 0) {
      compMap[root] = static_cast<int>(comps.size());
      comps.emplace_back();
    }
    comps[compMap[root]].push_back(u);
  }

  Board forcedIsolated;
  std::vector<CompFlatResult> compResults;

  for (const auto& comp : comps) {
    const int M = static_cast<int>(comp.size());
    if (M == 1) {
      forcedIsolated.push_back(freeCells[comp[0]]);
      continue;
    }
    if (M == 2) {
      CompFlatResult cr;
      cr.cells = {freeCells[comp[0]], freeCells[comp[1]]};
      cr.queenCount = 1;
      cr.flatBest = {0, 1};
      compResults.push_back(std::move(cr));
      continue;
    }

    std::vector<Cell> compCells(M);
    std::vector<std::array<int, 4>> localSegIds(M);
    std::array<int, 4> localSegCnt{0, 0, 0, 0};

    std::vector<int> remap(std::max({dirSegCount[0], dirSegCount[1], dirSegCount[2], dirSegCount[3]}), -1);
    for (int d = 0; d < 4; ++d) {
      for (int i = 0; i < M; ++i) {
        int gSeg = segId[comp[i]][d];
        if (remap[gSeg] < 0) remap[gSeg] = localSegCnt[d]++;
        localSegIds[i][d] = remap[gSeg];
      }
      for (int i = 0; i < M; ++i) remap[segId[comp[i]][d]] = -1;
    }
    for (int i = 0; i < M; ++i) compCells[i] = freeCells[comp[i]];

    if (M <= 64) {
      compResults.push_back(solveComponent<1>(std::move(compCells), std::move(localSegIds), localSegCnt));
    } else if (M <= 128) {
      compResults.push_back(solveComponent<2>(std::move(compCells), std::move(localSegIds), localSegCnt));
    } else {
      compResults.push_back(solveComponent<3>(std::move(compCells), std::move(localSegIds), localSegCnt));
    }
  }

  if (compResults.empty()) {
    return {forcedIsolated};
  }

  size_t totalBoards = 1;
  size_t totalQueens = forcedIsolated.size();
  std::vector<size_t> numChoices(compResults.size());
  for (size_t i = 0; i < compResults.size(); ++i) {
    size_t q = static_cast<size_t>(compResults[i].queenCount);
    size_t cnt = q == 0 ? 1 : (compResults[i].flatBest.size() / q);
    numChoices[i] = cnt;
    totalBoards *= cnt;
    totalQueens += q;
  }

  // Materialisasi langsung hasil Cartesian product tanpa alokasi Board perantara.
  std::vector<Board> result;
  result.reserve(totalBoards);
  for (size_t idx = 0; idx < totalBoards; ++idx) {
    Board b;
    b.reserve(totalQueens);
    b.insert(b.end(), forcedIsolated.begin(), forcedIsolated.end());
    size_t rem = idx;
    for (size_t ci = 0; ci < compResults.size(); ++ci) {
      size_t choice = rem % numChoices[ci];
      rem /= numChoices[ci];
      size_t q = static_cast<size_t>(compResults[ci].queenCount);
      const uint8_t* ptr = compResults[ci].flatBest.data() + choice * q;
      for (size_t j = 0; j < q; ++j) {
        b.push_back(compResults[ci].cells[ptr[j]]);
      }
    }
    result.push_back(std::move(b));
  }

  return result;
}
