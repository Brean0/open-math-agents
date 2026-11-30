#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

int main(int argc,char **argv) {
  if (argc != 2) return 2;
  std::ifstream input(argv[1]);
  if (!input) return 2;
  const std::vector<uint64_t> known{1,30,38,350,1603,1936,10176,11976,46123,58471,89870,176376};
  std::vector<uint64_t> fixed;
  constexpr uint64_t N=176376;
  std::vector<bool> seen(14185113);
  uint64_t previous=0,max=0;
  for (uint64_t i=1; i<=N; ++i) {
    uint64_t x;
    if (!(input>>x) || !x || x>=seen.size() || seen[x]) return 3;
    if (i<=2) {
      if (x!=(i==1 ? 1 : 3)) return 4;
    } else {
      if (!std::has_single_bit(x&previous) || std::gcd(x,previous)==1) return 5;
      // Every integer with one shared bit can be written uniquely as b+y,
      // where b is one bit of previous and y has no set bits in previous.
      for (uint64_t one=previous; one; one &= one-1) {
        const uint64_t b=one&-one;
        for (uint64_t y=0; b+y<x; y=((y|previous)+1)&~previous) {
          const auto j=b+y;
          if (!seen[j] && std::gcd(j,previous)>1) {
            std::cerr<<"smaller candidate "<<j<<" at index "<<i<<'\n'; return 6;
          }
        }
      }
      if(i<=1000) {
        uint64_t j=1;
        while(seen[j] || std::gcd(j,previous)==1 || std::popcount(j&previous)!=1) ++j;
        if(j!=x)return 7;
      }
    }
    if(x==i)fixed.push_back(i);
    seen[x]=true;if(max<x)max=x;
    if(i==N)std::cout<<"a("<<i-1<<")="<<previous<<" a("<<i<<")="<<x<<" maximum="<<max<<'\n';
    previous=x;
  }
  uint64_t extra;
  if(input>>extra || fixed!=known)return 8;
  std::cout<<"Independently checked every greedy choice through "<<N<<". Fixed indices:";
  for(auto k:fixed)std::cout<<' '<<k;
  std::cout<<'\n';
}
