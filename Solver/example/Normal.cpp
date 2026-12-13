#include <cstdint>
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
      syms[0][i] = n - 1 - pos[i];      // H: refleksi horizontal
      syms[1][i] = pos[ri];             // V: refleksi vertikal
      syms[2][i] = n - 1 - pos[ri];     // R180: rotasi 180 derajat
      syms[3][i] = inv[i];              // T: refleksi diagonal utama
      syms[4][i] = n - 1 - inv[ri];     // A: refleksi anti-diagonal
      syms[5][i] = n - 1 - inv[i];      // R90: rotasi 90 derajat
      syms[6][i] = inv[ri];             // R270: rotasi 270 derajat
    }

    // Pastikan pos adalah representasi leksikografis terkecil di orbit D4.
    for (int t = 0; t < 7; ++t) {
      if (lexLess(syms[t], pos, n)) return;
    }

    // Langsung hasilkan seluruh anggota orbit D4 yang unik tanpa buffer antara.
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
    full = (1u << n) - 1;
    const int h = n / 2;
    const unsigned borderCols = 1u | (1u << (n - 1));

    // Untuk c0 di [0 .. n/2 - 1], ratu pada 3 sisi batas lain tidak boleh lebih dekat ke sudut daripada c0.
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

}

std::vector<std::vector<int>> solveNQueens(int n) {
  if (n <= 0) return {};
  if (n == 1) return {{0}};
  if (n == 2 || n == 3) return {};

  NormalD4Solver s;
  s.n = n;
  return s.solve();
}
