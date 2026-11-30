#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using std::uint64_t;
using Mask = unsigned __int128;
using std::vector;
constexpr int W = 9699690;
using Pattern = vector<int>;
struct Window {Pattern ds; long double score;};
int count(Mask x) {return std::popcount((uint64_t)x)+std::popcount((uint64_t)(x>>64));}
int firstbit(Mask x){uint64_t lo=x;return lo?std::countr_zero(lo):64+std::countr_zero((uint64_t)(x>>64));}
vector<int> primes(int n){
 vector<bool> flag(n+1,true);
 for(int i=2;i*i<=n;++i)if(flag[i])for(int j=i*i;j<=n;j+=i)flag[j]=false;
 vector<int> out;for(int i=2;i<=n;i++)if(flag[i])out.push_back(i);
 return out;
}
vector<Window> windows(int target){
 vector<int> units;
 auto ps=primes(19);vector<bool> valid(W,true);
 for(int p:ps)for(int j=0;j<W;j+=p)valid[j]=false;
 for(int x=0;x<W;x++)if(valid[x])units.push_back(x);
 int cut=1;
 while(units[cut]-units[cut-1]<=10)cut++;
 vector<Window> out; Pattern run;
 for(int i=cut;i<cut+(int)units.size();i++){
   int x=units[i%units.size()]+(i>=(int)units.size()?W:0);
   if(!run.empty() && x-run.back()>10){if((int)run.size()>=target)out.push_back({run,0});run.clear();}
   run.push_back(x);
 }
 if((int)run.size()>=target)out.push_back({run,0});
 for(auto& w:out){
   // Bernoulli model conditional on avoiding primes through 19. Count expected windows
   // of 'target' consecutive surviving positions with no intervening gap above 10.
   int l=w.ds.size();vector<long double> dp(l,.26L);
   for(int k=1;k<target;++k){
     vector<long double> next(l,0);
     for(int j=1;j<l;j++){
       long double prob=.26L;
       for(int i=j-1;i>=0 && w.ds[j]-w.ds[i]<=10;--i){
         next[j]+=prob*dp[i];prob*=.74L;
       }
     }
     dp.swap(next);
   }
   w.score=std::accumulate(dp.begin(),dp.end(),0.L);
 }
 std::sort(out.begin(),out.end(),[](auto&a,auto&b){return a.score>b.score;});return out;
}
struct Filter { int prime;vector<Mask> masks; };
int main(int argc, char**argv){
 if(argc<6){std::cerr<<"start stop firstWindow windowCount target [seed-size]\n";return 2;}
 auto start=strtoull(argv[1],nullptr,10),stop=strtoull(argv[2],nullptr,10);
 int first=atoi(argv[3]),nWindows=atoi(argv[4]),goal=atoi(argv[5]);
 auto ww=windows(goal);auto ps=primes(std::sqrt(stop+2*W)+1);
 if(nWindows==0)nWindows=ww.size();
 auto time=std::chrono::steady_clock::now();size_t tested=0, more=0, shortPass=0;
 int best=0;
 for(int i=first;i<std::min(first+nWindows,(int)ww.size());i++){
  const auto& ds=ww[i].ds;assert(ds.size()<128);
  vector<Filter> ff;
  for(int p:ps)if(p>19 && p<=499){
    Filter f{p,vector<Mask>(p,(Mask(1)<<ds.size())-1)};
    int inv=1;
    while(((W%p)*inv)%p!=1)++inv;
    for(int j=0;j<(int)ds.size();j++){
      int index=(p-(ds[j]%p))*inv%p;
      f.masks[index]^=Mask(1)<<j;
    }
    ff.push_back(std::move(f));
  }
  std::array<Mask,5> near{};
  for(int b=1;b<=4;b++)for(int j=b;j<(int)ds.size();j++)if(ds[j]-ds[j-b]<=10)near[b]|=Mask(1)<<j;
  auto connected = [&](Mask bits){
    if(count(bits)<goal) return false;
    Mask cuts=bits & ~(((bits<<1)&near[1])|((bits<<2)&near[2])|
                        ((bits<<3)&near[3])|((bits<<4)&near[4]));
    cuts&=cuts-1;
    while(cuts){
      Mask below=(cuts&-cuts)-1;
      if(count(bits&below)>=goal)return true;
      bits&=~below;
      if(count(bits)<goal)return false;
      cuts&=cuts-1;
    }
    return true;
  };
  auto lo=start>uint64_t(ds.back())?(start-ds.back())/W:0;
  auto hi=stop/W+1;
  constexpr int B=1024;
  std::array<Mask,B> masks;
  for(auto chunk=lo;chunk<hi;chunk+=B){
    int n=std::min<uint64_t>(B,hi-chunk);
    std::fill(masks.begin(),masks.begin()+n,(Mask(1)<<ds.size())-1);
    for(const auto& f:ff) {
      if(f.prime>43)break;
      int p=f.prime;int src=chunk%p;
      for(int j=0;j<n;){
        int size=std::min(p-src,n-j);
        for(int m=0;m<size;m++)masks[j+m]&=f.masks[src+m];
        j+=size;src=0;
      }
    }
    for(int j=0;j<n;j++){
      auto base=(chunk+j)*W;
      auto m=masks[j];if(!connected(m))continue; ++shortPass;
      for(size_t h=0;h<ff.size();h++){
        const auto &f=ff[h]; if(f.prime<=43)continue;
        m&=f.masks[(chunk+j)%f.prime];
        if((h%4)==3 && !connected(m)){m=0;break;}
      }
      if(!connected(m))continue;
      int last=-100,cur=0,begin=0;Mask t=m;
      while(t){
        int idx=firstbit(t);t&=t-1;
        if(ds[idx]-last>10){cur=0;begin=idx;}
        cur++;last=ds[idx];
        if(cur>=goal){
          more++;
          int before=-100,ct=0;uint64_t left=0;
          for(Mask mm=m & (- (Mask(1)<<begin));mm;mm&=mm-1){
            int k=firstbit(mm);uint64_t v=base+ds[k];if(v<=113||v<start||v>=stop)continue;
            bool pr=true;
            for(int p:ps){if(p<=499)continue;if(uint64_t(p)*p>v)break;if(v%p==0){pr=false;break;}}
            if(!pr)continue;
            if(ds[k]-before>10){ct=0;left=v;}before=ds[k];ct++;
            if(ct>best){best=ct;std::cout<<"chain "<<ct<<" from "<<left<<" to "<<v<<" window "<<i<<std::endl;}
          }
          break;
        }
      }
    }tested+=n;
  }
  if((i-first+1)%128==0 || i==first || i+1==std::min(first+nWindows,(int)ww.size()))std::cout<<"window "<<i<<" of "<<ww.size()<<" cumulative lifts "<<tested<<" short "<<shortPass<<" candidates "<<more<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-time).count()<<std::endl;
 }
}
