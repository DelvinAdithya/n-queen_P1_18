#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

struct NormalD4Solver {
  int n;
  unsigned full;
  unsigned rowMask[12];
  int pos[12];
  std::vector<std::vector<int>> out;

  static uint64_t packSol(const int* arr, int n) {
    uint64_t v = 0;
    for (int r = 0; r < n; ++r) {
      v |= static_cast<uint64_t>(arr[r]) << (r * 4);
    }
    return v;
  }

  static bool lexLess(const int* a, const int* b, int n) {
    for (int i = 0; i < n; ++i) {
      if (a[i] != b[i]) return a[i] < b[i];
    }
    return false;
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
    out.emplace_back(pos, pos + n);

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
        out.emplace_back(syms[t], syms[t] + n);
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

  std::vector<std::vector<int>> solve() {
    if (n <= 0) return {};
    if (n == 1) return {{0}};
    if (n == 2 || n == 3) return {};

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

struct HolesSolver {
  int n;
  unsigned full;
  unsigned okRow[12];
  unsigned okCol[12];
  int pos[12];
  std::vector<uint64_t> packedSols;

  void recordSol() {
    uint64_t v = 0;
    for (int r = 0; r < n; ++r) v |= static_cast<uint64_t>(pos[r]) << (r * 4);
    packedSols.push_back(v);
  }

  // DFS bipartite matching Kuhn (baris -> kolom) untuk cek cepat kelayakan kondisi Hall.
  bool kuhn(int r, unsigned& visCols, int* colOwner) const {
    unsigned av = okRow[r] & ~visCols;
    while (av) {
      unsigned bit = av & -av;
      av ^= bit;
      visCols |= bit;
      int c = __builtin_ctz(bit);
      if (colOwner[c] < 0 || kuhn(colOwner[c], visCols, colOwner)) {
        colOwner[c] = r;
        return true;
      }
    }
    return false;
  }

  bool hasPerfectMatching() const {
    int colOwner[12];
    for (int c = 0; c < n; ++c) colOwner[c] = -1;
    for (int r = 0; r < n; ++r) {
      unsigned visCols = 0;
      if (!kuhn(r, visCols, colOwner)) return false;
    }
    return true;
  }

  // Dual Row+Column MRV + Iterative Unit Propagation Cascade + Depth-2 Unroll:
  //   d1    menyimpan bit (c - r + n - 1) -> baris r mengecek (d1 >> (n - 1 - r))
  //   d1Rev menyimpan bit (r - c + n - 1) -> kolom c mengecek (d1Rev >> (n - 1 - c))
  //   d2    menyimpan bit (r + c)         -> baris r mengecek (d2 >> r), kolom c mengecek (d2 >> c)
  void dfs(unsigned remRows, unsigned remCols, unsigned d1, unsigned d1Rev, unsigned d2) {
    bool bestIsCol = false;
    int bestIdx = -1;
    int bestCnt = n + 1;
    unsigned bestAv = 0;

    // Loop iteratif untuk Unit Propagation beruntun (naked singles pada baris & kolom).
    while (true) {
      int remCnt = __builtin_popcount(remRows);
      if (remCnt == 0) {
        recordSol();
        return;
      }
      if (remCnt == 1) {
        int r = __builtin_ctz(remRows);
        unsigned cols = full ^ remCols;
        unsigned av = okRow[r] & ~(cols | (d1 >> (n - 1 - r)) | (d2 >> r));
        if (av) {
          pos[r] = __builtin_ctz(av);
          recordSol();
        }
        return;
      }
      if (remCnt == 2) {
        int r1 = __builtin_ctz(remRows);
        int r2 = __builtin_ctz(remRows ^ (1u << r1));
        unsigned cols = full ^ remCols;
        unsigned av1 = okRow[r1] & ~(cols | (d1 >> (n - 1 - r1)) | (d2 >> r1));
        if (!av1) return;
        unsigned av2Base = okRow[r2] & ~cols;
        if (!av2Base) return;
        int d1Shift1 = n - 1 - r1;
        int d1Shift2 = n - 1 - r2;
        while (av1) {
          unsigned cbit = av1 & -av1;
          av1 ^= cbit;
          unsigned nd1 = d1 | (cbit << d1Shift1);
          unsigned nd2 = d2 | (cbit << r1);
          unsigned av2 = av2Base & ~(cbit | (nd1 >> d1Shift2) | (nd2 >> r2));
          if (av2) {
            pos[r1] = __builtin_ctz(cbit);
            pos[r2] = __builtin_ctz(av2);
            recordSol();
          }
        }
        return;
      }

      unsigned rows = full ^ remRows;
      unsigned cols = full ^ remCols;

      bestIsCol = false;
      bestIdx = -1;
      bestCnt = n + 1;
      bestAv = 0;

      unsigned possibleCols = cols;
      unsigned mr = remRows;
      while (mr) {
        unsigned rbit = mr & -mr;
        mr ^= rbit;
        int r = __builtin_ctz(rbit);
        unsigned av = okRow[r] & ~(cols | (d1 >> (n - 1 - r)) | (d2 >> r));
        if (!av) return;
        int cnt = __builtin_popcount(av);
        if (cnt == 1) {
          int c = __builtin_ctz(av);
          pos[r] = c;
          remRows ^= rbit;
          remCols ^= av;
          d1 |= av << (n - 1 - r);
          d1Rev |= 1u << (r - c + n - 1);
          d2 |= av << r;
          bestCnt = 1;
          break;
        }
        possibleCols |= av;
        if (cnt < bestCnt) {
          bestIsCol = false;
          bestIdx = r;
          bestCnt = cnt;
          bestAv = av;
        }
      }
      if (bestCnt == 1) continue;
      if (possibleCols != full) return;

      unsigned possibleRows = rows;
      unsigned mc = remCols;
      while (mc) {
        unsigned cbit = mc & -mc;
        mc ^= cbit;
        int c = __builtin_ctz(cbit);
        unsigned av = okCol[c] & ~(rows | (d1Rev >> (n - 1 - c)) | (d2 >> c));
        if (!av) return;
        int cnt = __builtin_popcount(av);
        if (cnt == 1) {
          int r = __builtin_ctz(av);
          pos[r] = c;
          remRows ^= av;
          remCols ^= cbit;
          d1 |= 1u << (c - r + n - 1);
          d1Rev |= av << (n - 1 - c);
          d2 |= av << c;
          bestCnt = 1;
          break;
        }
        possibleRows |= av;
        if (cnt < bestCnt) {
          bestIsCol = true;
          bestIdx = c;
          bestCnt = cnt;
          bestAv = av;
        }
      }
      if (bestCnt == 1) continue;
      if (possibleRows != full) return;
      break;
    }

    if (!bestIsCol) {
      int r = bestIdx;
      unsigned nextRows = remRows ^ (1u << r);
      int d1Shift = n - 1 - r;
      while (bestAv) {
        unsigned cbit = bestAv & -bestAv;
        bestAv ^= cbit;
        int c = __builtin_ctz(cbit);
        pos[r] = c;
        dfs(nextRows, remCols ^ cbit,
            d1 | (cbit << d1Shift),
            d1Rev | (1u << (r - c + n - 1)),
            d2 | (cbit << r));
      }
    } else {
      int c = bestIdx;
      unsigned nextCols = remCols ^ (1u << c);
      int d1RevShift = n - 1 - c;
      while (bestAv) {
        unsigned rbit = bestAv & -bestAv;
        bestAv ^= rbit;
        int r = __builtin_ctz(rbit);
        pos[r] = c;
        dfs(remRows ^ rbit, nextCols,
            d1 | (1u << (c - r + n - 1)),
            d1Rev | (rbit << d1RevShift),
            d2 | (rbit << c));
      }
    }
  }
};

}

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  if (n <= 0) return {};

  HolesSolver s;
  s.n = n;
  s.full = (1u << n) - 1;
  for (int i = 0; i < n; ++i) {
    s.okRow[i] = 0;
    s.okCol[i] = 0;
  }

  int holeCount = 0;
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == 'H') {
        ++holeCount;
      } else {
        s.okRow[r] |= 1u << c;
        s.okCol[c] |= 1u << r;
      }
    }
  }

  if (holeCount == 0) {
    NormalD4Solver ns;
    ns.n = n;
    return ns.solve();
  }

  for (int i = 0; i < n; ++i) {
    if (s.okRow[i] == 0 || s.okCol[i] == 0) return {};
  }
  if (!s.hasPerfectMatching()) return {};

  s.dfs(s.full, s.full, 0, 0, 0);

  std::vector<std::vector<int>> out;
  out.reserve(s.packedSols.size());
  int buf[12];
  for (uint64_t pk : s.packedSols) {
    for (int r = 0; r < n; ++r) buf[r] = static_cast<int>((pk >> (r * 4)) & 15ULL);
    out.emplace_back(buf, buf + n);
  }
  return out;
}
