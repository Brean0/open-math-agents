#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <string>

int main(int argc, char **argv) {
  const unsigned limit = argc>1 ? std::stoul(argv[1]) : 500000;
  std::ofstream transcript;
  if(argc>2) {transcript.open(argv[2]); if(!transcript) return 2; transcript<<"1\n3\n";}
  std::unordered_set<uint64_t> used{1,3};
  std::unordered_map<uint64_t,uint64_t> least;
  std::vector<unsigned> primes;
  constexpr unsigned bound=1000000;
  std::vector<bool> composite(bound+1);
  for (unsigned p=2;p<=bound;++p) if (!composite[p]) {
    primes.push_back(p);
    if(p<=bound/p) for(unsigned x=p*p;x<=bound;x+=p) composite[x]=true;
  }
  uint64_t cur=3, max=3;
  for(unsigned n=3;n<=limit;++n) {
    uint64_t rem=cur;
    std::vector<uint64_t> factors;
    for(uint64_t p:primes){
      if (p>rem/p) break;
      if(rem%p==0){factors.push_back(p);do rem/=p;while(rem%p==0);}
    }
    if (rem>uint64_t(bound)*bound) return 3;
    if(rem>1) factors.push_back(rem);
    uint64_t best=std::numeric_limits<uint64_t>::max();
    for(uint64_t p:factors){
      auto &m=least[p];
      if(!m)m=p;
      while(used.contains(m))m+=p;
      for(uint64_t x=m;x<best;x+=p){
        if(std::has_single_bit(x&cur)&&!used.contains(x)){best=x;break;}
        if(x>std::numeric_limits<uint64_t>::max()-p)return 4;
      }
    }
    if(best==std::numeric_limits<uint64_t>::max())return 5;
    used.insert(best);
    if(transcript.is_open())transcript<<best<<'\n';
    if(best>max)max=best;
    if(n==best){std::cout<<"fixed "<<n<<" previous "<<cur<<" maximum "<<max<<std::endl;if(n>100000)return 0;}
    cur=best;
  }
  std::cout<<"reached "<<limit<<" maximum "<<max<<'\n';
}
