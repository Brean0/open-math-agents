#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U=std::uint64_t;
int main(int argc,char **argv){
 U terms=argc>1?std::strtoull(argv[1],nullptr,10):1000000;
 std::array<unsigned,10000> sums{};
 for(unsigned k=1;k<sums.size();k++) sums[k]=sums[k/10]+k%10;
 auto ds=[&](U x){unsigned s=0; do{s+=sums[x%10000];x/=10000;}while(x);return s;};
 auto isprime=[](unsigned n){if(n<2)return false;for(unsigned p=2;p*p<=n;p++)if(n%p==0)return false;return true;};
 std::vector<U> used(terms/16+2),head(256),first(256);
 auto reserve=[&](U x){if(x/64>=used.size())used.resize(std::max<U>(x/64+1,used.size()*2));};
 auto has=[&](U x){return ((used[x/64]>>(x%64))&1u)!=0;};
 auto mark=[&](U x){used[x/64]|=U(1)<<(x%64);};
 U x=1,prev=0,maxval=1;mark(x);
 unsigned largestPrime=0,largestSum=0;
 for(U n=1; n<=terms;n++){
  unsigned digit=ds(x); unsigned d=digit+1;
  if(!first[digit]) {
   first[digit]=n;
   std::cout<<"sum "<<digit<<" first "<<n<<" value "<<x<<" previous "<<prev<<" driver "<<(n==1?0:ds(prev)+1)<<" record "<<(digit>largestSum)<<" prime "<<(isprime(d)?d:0)<<"\n";
   largestSum=std::max(largestSum,digit);
   if(isprime(d)){
    if(largestPrime>=d)std::cout<<"PRIME INVERSION "<<largestPrime<<" "<<d<<"\n";
    largestPrime=std::max(largestPrime,d);
   }
  }
  U &v=head[d];if(!v)v=d;reserve(v);
  while(has(v)){v+=d;reserve(v);}
  prev=x;x=v;
  mark(x);maxval=std::max(maxval,x);
 }
 std::cout<<"terms "<<terms<<" max "<<maxval<<" next "<<x<<" prime max "<<largestPrime<<"\n";
}
