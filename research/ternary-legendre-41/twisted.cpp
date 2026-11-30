#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

using Mask=unsigned __int128;
using U=std::uint64_t;
using Group=std::vector<std::pair<int,int>>;
using Word=std::array<U,4>;
const int maxWords=750000, maxTotal=1200000;
int pop(Mask x){return std::popcount(static_cast<U>(x))+std::popcount(static_cast<U>(x>>64));}
struct Orbit {Mask bits[2]{};int count[2]{};bool forced=false;};
struct Family {Group group;std::vector<Orbit> orbits;int size;};

Group close(int n,Group generators){
    Group g{{1,0}};
    std::vector<int> flag(n,-1);flag[1]=0;
    for(size_t i=0;i<g.size();i++)for(auto [h,tw]:generators){
        int v=h*g[i].first%n,sg=tw^g[i].second;
        if(flag[v]>=0){if(flag[v]!=sg)return {};continue;}
        flag[v]=sg;g.push_back({v,sg});
    }
    std::sort(g.begin(),g.end());return g;
}
std::vector<Orbit> orbits(int n,const Group& group){
    Mask visited=0;std::vector<Orbit> result;
    for(int i=0;i<n;i++){
        if(visited&(Mask(1)<<i))continue;
        Orbit o;
        for(auto [h,t]:group)o.bits[t]|=Mask(1)<<(i*h%n);
        o.forced=bool(o.bits[0]&o.bits[1]);
        if(o.forced){o.bits[0]|=o.bits[1];o.bits[1]=0;}
        for(int k=0;k<2;k++)o.count[k]=pop(o.bits[k]);
        visited|=o.bits[0]|o.bits[1];result.push_back(o);
    }
    std::sort(result.begin(),result.end(),[](const Orbit&a,const Orbit&b){
        return a.forced!=b.forced?a.forced:(a.count[0]+a.count[1]>b.count[0]+b.count[1]);
    });
    return result;
}
int countWords(int n,const std::vector<Orbit>& orbs){
    const int a=(n-2)/3,b=(n+1)/3;
    std::array<std::array<int,34>,34> dp{};dp[0][0]=1;
    int sofar=0;
    for(auto &o:orbs){
        std::array<std::array<int,34>,34> next{};
        int l=o.count[0]+o.count[1];sofar+=l;
        for(int x=0;x<=a;x++)for(int y=0;y<=b;y++)if(dp[x][y])
            for(int k=0;k<(o.forced?1:3);k++){
                int xx=x+(k==0?l:0), yy=y+(k==0?0:o.count[k-1]);
                if(xx>a||yy>b||sofar-xx-yy>b)continue;
                next[xx][yy]=std::min(maxWords+1,dp[x][y]+next[xx][yy]);
            }
        dp=next;
    }
    return dp[a][b];
}
struct Search {
    int n, half, E, D;
    Mask full,m[3]{};
    long long generated=0;
    int witnessCount=0;
    std::unordered_multimap<U,Word> words;
    explicit Search(int n):n(n),half(n/2),E((2*n-4)/3),D((2*n+2)/3),full((Mask(1)<<n)-1){}
    Mask rot(Mask a,int d)const{return ((a>>d)|(a<<(n-d)))&full;}
    void extendHash(U& h,int y)const{h=(h^static_cast<unsigned char>(y))*0x100000001b3ULL;}
    Word pack()const{return {U(m[0]),U(m[0]>>64),U(m[1]),U(m[1]>>64)};}
    std::string unpack(const Word& w)const{
        Mask m0=Mask(w[0])|(Mask(w[1])<<64),m1=Mask(w[2])|(Mask(w[3])<<64);
        std::string result;
        for(int i=0;i<n;i++)result+=((m0>>i)&1)?'0':((m1>>i)&1)?'1':'2';
        return result;
    }
    bool verify(const std::string&a,const std::string&b)const{
        for(int t=1;t<n;t++){
            std::array<int,3> c{};
            for(auto&w:{a,b})for(int i=0;i<n;i++)c[(w[i]-w[(i+t)%n]+3)%3]++;
            if(c!=std::array<int,3>{E,D,D})return false;
        }
        return true;
    }
    void word(){
        ++generated;
        U key=0xcbf29ce484222325ULL, complement=key;
        for(int d=1;d<=half;d++){
            Mask r[3];for(int k=0;k<3;k++)r[k]=rot(m[k],d);
            int e=pop((m[0]&r[0])|(m[1]&r[1])|(m[2]&r[2]));
            int v=pop((m[0]&r[1])|(m[1]&r[2])|(m[2]&r[0]));
            if(e>E||v>D||n-e-v>D)return;
            extendHash(key,e);extendHash(key,v);extendHash(complement,E-e);extendHash(complement,D-v);
        }
        Word data=pack();
        auto check=[&](const Word& candidate){
            auto a=unpack(data),b=unpack(candidate);
            if(!verify(a,b))return;
            std::ofstream("witness"+std::to_string(n)+".txt")<<a<<'\n'<<b<<'\n';
            std::cout<<"VERIFIED WITNESS length "<<n<<'\n'<<a<<'\n'<<b<<std::endl;
            witnessCount++;
        };
        if(key==complement){check(data);if(witnessCount)return;}
        auto [first,last]=words.equal_range(complement);
        for(;first!=last;++first){check(first->second);if(witnessCount)return;}
        words.emplace(key,data);
    }
    void enumerate(const Family& f){
        int rem[3]={(n-2)/3,(n+1)/3,(n+1)/3};
        auto rec=[&](auto&& self,size_t i)->void{
            if(witnessCount)return;
            if(i==f.orbits.size()){word();return;}
            const auto& o=f.orbits[i];int l=o.count[0]+o.count[1];
            if(rem[0]>=l){
                Mask bits=o.bits[0]|o.bits[1];m[0]|=bits;rem[0]-=l;self(self,i+1);
                rem[0]+=l;m[0]^=bits;
            }
            if(o.forced)return;
            for(int k=0;k<2;k++){
                int c=1+k,d=2-k;
                if(rem[c]<o.count[0]||rem[d]<o.count[1])continue;
                rem[c]-=o.count[0];rem[d]-=o.count[1];
                m[c]|=o.bits[0];m[d]|=o.bits[1];self(self,i+1);
                m[c]^=o.bits[0];m[d]^=o.bits[1];
                rem[c]+=o.count[0];rem[d]+=o.count[1];
            }
        };rec(rec,0);
    }
};
int main(int argc,char**argv){
    for(int n=41;n<=98;n+=3){
        if(argc>1 && n!=std::stoi(argv[1]))continue;
        if(n==80)continue;
        std::set<Group> unique;Group generators;
        for(int h=2;h<n;h++)if(std::gcd(h,n)==1)for(int t:{0,1}){
            auto g=close(n,{{h,t}});if(!g.empty()&&unique.insert(g).second)generators.push_back({h,t});
        }
        for(size_t i=0;i<generators.size();i++)for(size_t j=0;j<i;j++){
            auto g=close(n,{generators[i],generators[j]});
            if(!g.empty())unique.insert(g);
        }
        std::vector<Family> families;
        for(const auto &g:unique){
            auto orbs=orbits(n,g);
            int count=countWords(n,orbs);
            if(count>0&&count<=maxWords)families.push_back({g,orbs,count});
        }
        std::sort(families.begin(),families.end(),[](const Family&a,const Family&b){return a.size<b.size;});
        Search search(n);int complete=0;
        for(const auto& f:families){
            if(search.generated+f.size>maxTotal)break;
            search.enumerate(f);complete++;
            if(search.witnessCount)break;
        }
        std::cout<<"length "<<n<<" completed "<<complete<<" families, visited "<<search.generated<<" words"<<std::endl;
    }
}
