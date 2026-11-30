#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <fstream>
#include <string>
#include <vector>

// At a leaf, bit t means that the integer 64*b + t is still unused.
// An interior node stores the union of the corresponding leaves.
class Candidates {
  unsigned blocks, depth;
  std::vector<uint64_t> available;
  uint64_t lowMasks[64] = {};

  unsigned first(unsigned node, unsigned level, unsigned base, unsigned prior) const {
    uint64_t mask = available[node] & lowMasks[prior & 63];
    if (!mask) return 0;
    if (!level) {
      while (mask) {
        unsigned x = base * 64 + std::countr_zero(mask);
        if (x != prior + 1 && std::gcd(x, prior) == 1) return x;
        mask &= mask - 1;
      }
      return 0;
    }
    unsigned x = first(2*node, level-1, base, prior);
    unsigned half = 1U << (level-1);
    if (x || ((prior >> 6) & half)) return x;
    return first(2*node+1, level-1, base+half, prior);
  }

public:
  explicit Candidates(unsigned bits) : blocks(1U << (bits-6)), depth(bits-6),
                                      available(2*blocks, UINT64_MAX) {
    for (unsigned r=0; r<64; ++r)
      for (unsigned t=0; t<64; ++t)
        if (!(t&r)) lowMasks[r] |= uint64_t(1) << t;
    erase(0); erase(1);
  }
  void erase(unsigned x) {
    unsigned leaf = blocks + (x >> 6);
    available[leaf] &= ~(uint64_t(1) << (x & 63));
    for (leaf/=2; leaf; leaf/=2) {
      uint64_t joined = available[2*leaf] | available[2*leaf+1];
      if (available[leaf] == joined) break;
      available[leaf] = joined;
    }
  }
  unsigned next(unsigned prior) const { return first(1, depth, 0, prior); }
};

int main(int argc, char **argv) {
  unsigned limit = argc > 1 ? std::stoul(argv[1]) : 2000000;
  std::ofstream transcript;
  if (argc > 2) {
    transcript.open(argv[2]);
    if (!transcript) return 3;
    transcript << "1\n";
  }
  Candidates candidates(25);
  unsigned x = 1, maxX = 1;
  uint64_t hash = (UINT64_C(14695981039346656037) ^ 1)*UINT64_C(1099511628211);
  std::puts("fixed 1");
  for (unsigned n=2; n<=limit; ++n) {
    unsigned prev = x;
    x = candidates.next(prev);
    if (!x) { std::fprintf(stderr,"search cap exhausted at %u\n",n); return 2; }
    candidates.erase(x);
    if (transcript.is_open()) transcript << x << "\n";
    hash = (hash ^ x)*UINT64_C(1099511628211);
    maxX=std::max(maxX,x);
    if (x == n) {
      std::printf("fixed %u previous %u maximum %u hash %016llx\n",n,prev,maxX,(unsigned long long)hash);
      std::fflush(stdout);
      if (n>100000) return 0;
    }
  }
  std::printf("limit %u largest %u hash %016llx\n", limit, maxX,(unsigned long long)hash);
}
