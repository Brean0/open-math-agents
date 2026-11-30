#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
#include <unistd.h>

using M=std::uint32_t;
constexpr M FULL=(1u<<19)-1;
M rotate(M x,int d){return ((x>>d)|(x<<(19-d)))&FULL;}
using CKey=std::array<int,7>;
using GKey=std::array<std::int8_t,18>;
struct Hash{
    std::size_t operator()(const GKey&k)const{
        std::uint64_t h=0xcbf29ce484222325ULL;
        for(auto x:k)h=(h^static_cast<std::uint8_t>(x))*0x100000001b3ULL;
        return h^(h>>32);
    }
};
struct Base {
    std::array<int,19> v{};
    std::array<std::array<M,3>,9> matches{};
    std::array<std::array<int,3>,9> counts{};
    M mixed=0;
    void setMasks(){
        M colors[3]={};
        for(int j=0;j<19;j++)if(v[j]>=3){mixed|=1u<<j;colors[v[j]-3]|=1u<<j;}
        for(int d=1;d<=9;d++)for(int r=0;r<3;r++){
            M bits=0;
            for(int a=0;a<3;a++)bits|=colors[a]&rotate(colors[(a+r)%3],d);
            matches[d-1][r]=bits;counts[d-1][r]=std::popcount(bits);
        }
    }
    GKey signature(M neg)const{
        GKey k;
        for(int d=1;d<=9;d++){
            M disagreement=neg^rotate(neg,d);int w[3];
            for(int r=0;r<3;r++)w[r]=counts[d-1][r]-2*std::popcount(matches[d-1][r]&disagreement);
            k[2*d-2]=w[0]-w[2];k[2*d-1]=w[1]-w[2];
        }
        return k;
    }
    CKey compression()const{
        CKey k{};for(auto x:v)k[0]+=x<3;
        const int reps[]={1,2,4};int pos=1;
        for(int d:reps){
            int w[3]={};
            for(int i=0;i<19;i++){
                int a=v[i],b=v[(i+d)%19];
                w[(b%3-a%3+3)%3]+=(a<3?2:-1)*(b<3?2:-1);
            }
            k[pos++]=w[0]-w[2];k[pos++]=w[1]-w[2];
        }
        return k;
    }
    template <class F> void orientations(F fn)const{
        M free=mixed&(mixed-1); // Fix one sign via global exchange of parity rows.
        M neg=free;while(true){fn(neg);if(!neg)break;neg=(neg-1)&free;}
    }
    std::string lift(M neg)const{
        std::string result(38,'0');
        for(int i=0;i<38;i++){
            int s=v[i%19];
            if(s>=3){int swapped=(neg>>(i%19))&1;s=((s-3)+1+(swapped^(i%2)))%3;}
            result[i]+=s;
        }
        return result;
    }
};
CKey complement(CKey k){
    k[0]=12-k[0];for(int p=1;p<7;p+=2){k[p]=-4-k[p];k[p+1]=-k[p+1];}return k;
}
void verify(const std::string&a,const std::string&b){
    for(auto& w:{a,b})
        for(int c=0;c<3;c++)if(std::count(w.begin(),w.end(),'0'+c)!=(c?13:12))std::abort();
    for(int s=1;s<38;s++){
        std::array<int,3> h{};
        for(auto& w:{a,b})for(int i=0;i<38;i++)h[(w[i]-w[(i+s)%38]+3)%3]++;
        if(h!=std::array<int,3>{24,26,26})std::abort();
    }
}
int main(){
    std::ofstream("compress38.pid")<<getpid()<<'\n';
    std::vector<std::vector<int>> orbits;
    M seen=0;for(int j=0;j<19;j++)if(!(seen&(1u<<j))){
        std::vector<int> orbit;int i=j;
        do{orbit.push_back(i);seen|=1u<<i;i=7*i%19;}while(i!=j);
        orbits.push_back(orbit);
    }
    std::vector<Base> bases;
    std::map<CKey,std::vector<int>> groups;
    for(int id=0;id<279936;id++){
        int digits=id;Base b;int content[3]={};
        for(auto& orbit:orbits){
            int v=digits%6;digits/=6;
            for(int i:orbit){b.v[i]=v;if(v<3)content[v]+=2;else for(int t=0;t<3;t++)content[t]+=t!=v-3;}
        }
        if(content[0]!=12||content[1]!=13||content[2]!=13)continue;
        b.setMasks();groups[b.compression()].push_back(bases.size());bases.push_back(b);
    }
    long long compatible=0, refs=0, looks=0;
    std::cout<<"Normalized compressed bases="<<bases.size()<<" classes="<<groups.size()<<std::endl;
    for(auto& [key,v]:groups){
        auto ck=complement(key);
        auto it=groups.find(ck);
        if(it==groups.end()||ck<key)continue;
        auto* left=&v;auto* right=&it->second;
        compatible+=left->size()*right->size();
        auto size=[&](const auto& side){return side.size()*(1ULL<<(std::popcount(bases[side[0]].mixed)-1));};
        if(size(*left)>size(*right))std::swap(left,right);
        std::unordered_map<GKey,std::pair<int,M>,Hash> cache;
        for(int b:*left)bases[b].orientations([&](M sign){
            cache.emplace(bases[b].signature(sign),std::make_pair(b,sign));refs++;
        });
        for(int b:*right)bases[b].orientations([&](M sign){
            GKey k=bases[b].signature(sign);for(auto& x:k)x=-x;
            auto hit=cache.find(k);looks++;
            if(hit!=cache.end()){
                auto [c,other]=hit->second;
                std::string A=bases[b].lift(sign), B=bases[c].lift(other);
                verify(A,B);
                std::ofstream("witness38.txt")<<A<<"\n"<<B<<'\n';
                std::cout<<"VERIFIED WITNESS length 38\n"<<A<<"\n"<<B<<std::endl;std::exit(0);
            }
        });
    }
    std::cout<<"EXHAUSTED base pair count="<<compatible<<" stored orientations="<<refs<<" queried="<<looks<<std::endl;
    return 0;
}
