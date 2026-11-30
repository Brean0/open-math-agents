#include <cstdint>
#include <cstdio>
#include <fstream>
#include <numeric>
#include <vector>

// Independent increasing enumeration. The operation
// ((v | previous) + 1) & ~previous increments only the allowed bits.
int main(int argc, char **argv) {
  if (argc != 2) return 2;
  std::ifstream input(argv[1]);
  if (!input) return 2;
  constexpr uint32_t target = 106774;
  const std::vector<uint32_t> expected{
    1, 3, 5, 12, 21, 26, 44, 49, 227, 3488, 5890, 9067, 9310, 37625, 74702, target
  };
  std::vector<bool> used(1U << 20, false);
  std::vector<uint32_t> fixed;
  used[0] = true;
  uint32_t previous = 0;
  for (uint32_t n = 1; n <= target; ++n) {
    uint32_t x = 1;
    if (n > 1) {
      uint32_t v = 0;
      do {
        v = ((v | previous) + 1) & ~previous;
        if (v >= used.size()) return 3;
      } while (used[v] || v == previous + 1 || std::gcd(v, previous) != 1);
      x = v;
    }
    uint32_t reference;
    if (!(input >> reference) || x != reference) return 4;
    if (n <= 1000 && n > 1) {
      uint32_t d = 1;
      while (used[d] || (d & previous) || d == previous+1 || std::gcd(d, previous) != 1) ++d;
      if (d != x) return 5;
    }
    if (x == n) fixed.push_back(n);
    if (n == target)
      std::printf("a(%u)=%u, a(%u)=%u\n",n-1, previous,n,x);
    used[x] = true;
    previous = x;
  }
  uint32_t excess;
  if ((input >> excess) || fixed != expected) return 6;
  std::printf("All %u terms agree exactly. The fixed indices are", target);
  for (auto n : fixed) std::printf(" %u", n);
  std::puts(".");
}
