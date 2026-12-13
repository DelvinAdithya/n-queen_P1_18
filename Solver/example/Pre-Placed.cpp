#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

struct NormalMirrorSolver {
  int n;
  unsigned full;
  int pos[12];
  std::vector<std::vector<int>> out;

  void dfs(int r, unsigned cols, unsigned a, unsigned b) {
    unsigned av = full & ~(cols | a | b);
    if (r == n - 2) {
      while (av) {
        unsigned bit = av & -av;
        av ^= bit;
        unsigned avLast = full & ~((cols | bit) | ((a | bit) << 1) | ((b | bit) >> 1));
        if (avLast) {
          pos[r] = __builtin_ctz(bit);
          pos[r + 1] = __builtin_ctz(avLast);
          out.emplace_back(pos, pos + n);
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
    std::vector<size_t> bucketEnd(h + 1, 0);
    for (int c = 0; c < h; ++c) {
      unsigned bit = 1u << c;
      pos[0] = c;
      dfs(1, bit, bit << 1, bit >> 1);
      bucketEnd[c + 1] = out.size();
    }

    size_t centerStart = out.size();
    if (n & 1) {
      unsigned bit0 = 1u << h;
      pos[0] = h;
      unsigned a1 = (bit0 << 1) & full;
      unsigned b1 = bit0 >> 1;
      unsigned av1 = full & ~(bit0 | a1 | b1) & ((1u << h) - 1);
      while (av1) {
        unsigned bit1 = av1 & -av1;
        av1 ^= bit1;
        pos[1] = __builtin_ctz(bit1);
        dfs(2, bit0 | bit1, (a1 | bit1) << 1, (b1 | bit1) >> 1);
      }
    }
    size_t centerEnd = out.size();

    out.reserve(centerEnd + bucketEnd[h] + (centerEnd - centerStart));
    for (size_t i = centerEnd; i > centerStart; --i) {
      std::vector<int> m = out[i - 1];
      for (int k = 1; k < n; ++k) m[k] = n - 1 - m[k];
      out.push_back(std::move(m));
    }
    for (int c = h - 1; c >= 0; --c) {
      for (size_t i = bucketEnd[c + 1]; i > bucketEnd[c]; --i) {
        std::vector<int> m = out[i - 1];
        for (int k = 0; k < n; ++k) m[k] = n - 1 - m[k];
        out.push_back(std::move(m));
      }
    }
    return std::move(out);
  }
};

struct PreplacedSolver {
  int n;
  unsigned full;
  int pos[12];
  std::vector<std::vector<int>> out;

  // Backtracking dengan MRV (Minimum Remaining Values) + Forward Checking + Konsistensi Kolom.
  // Encoding diagonal:
  //   d1 menyimpan bit (c - r + n - 1) -> untuk baris r, geser kanan (n - 1 - r) menyelaraskan bit c.
  //   d2 menyimpan bit (r + c)         -> untuk baris r, geser kanan r menyelaraskan bit c.
  void dfs(unsigned remRows, unsigned cols, unsigned d1, unsigned d2) {
    if ((remRows & (remRows - 1)) == 0) {
      int r = __builtin_ctz(remRows);
      unsigned av = full & ~(cols | (d1 >> (n - 1 - r)) | (d2 >> r));
      if (av) {
        pos[r] = __builtin_ctz(av);
        out.emplace_back(pos, pos + n);
      }
      return;
    }

    int bestR = -1;
    int bestCnt = n + 1;
    unsigned bestAv = 0;
    unsigned possibleCols = cols;

    unsigned m = remRows;
    while (m) {
      unsigned rbit = m & -m;
      m ^= rbit;
      int r = __builtin_ctz(rbit);
      unsigned av = full & ~(cols | (d1 >> (n - 1 - r)) | (d2 >> r));
      if (!av) return;  // Forward checking: baris r tidak punya kolom valid
      int cnt = __builtin_popcount(av);
      if (cnt == 1) {
        bestR = r;
        bestCnt = 1;
        bestAv = av;
        break;  // Unit propagation: penempatan paksa (hanya 1 pilihan)
      }
      possibleCols |= av;
      if (cnt < bestCnt) {
        bestCnt = cnt;
        bestR = r;
        bestAv = av;
      }
    }

    if (bestCnt > 1 && possibleCols != full) return;  // Gagal arc-consistency kolom

    unsigned nextRows = remRows ^ (1u << bestR);
    int d1Shift = n - 1 - bestR;
    while (bestAv) {
      unsigned bit = bestAv & -bestAv;
      bestAv ^= bit;
      pos[bestR] = __builtin_ctz(bit);
      dfs(nextRows, cols | bit, d1 | (bit << d1Shift), d2 | (bit << bestR));
    }
  }
};

}

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  if (n <= 0) return {};
  if (preplaced.empty()) {
    NormalMirrorSolver ns;
    ns.n = n;
    return ns.solve();
  }

  PreplacedSolver s;
  s.n = n;
  s.full = (1u << n) - 1;
  unsigned fixedRows = 0;
  unsigned cols = 0;
  unsigned d1 = 0;
  unsigned d2 = 0;

  for (const auto& q : preplaced) {
    int r = q.first;
    int c = q.second;
    if (r < 0 || r >= n || c < 0 || c >= n) return {};
    unsigned rbit = 1u << r;
    unsigned cbit = 1u << c;
    unsigned d1bit = 1u << (c - r + n - 1);
    unsigned d2bit = 1u << (r + c);
    if ((fixedRows & rbit) || (cols & cbit) || (d1 & d1bit) || (d2 & d2bit)) return {};
    fixedRows |= rbit;
    cols |= cbit;
    d1 |= d1bit;
    d2 |= d2bit;
    s.pos[r] = c;
  }

  unsigned remRows = s.full & ~fixedRows;
  if (remRows == 0) {
    s.out.emplace_back(s.pos, s.pos + n);
    return std::move(s.out);
  }

  s.dfs(remRows, cols, d1, d2);
  return std::move(s.out);
}
