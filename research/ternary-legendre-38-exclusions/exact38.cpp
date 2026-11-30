#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using Mask=std::uint32_t;
using Key=std::uint64_t;
constexpr Mask full=(1u<<19)-1;
Mask rotate(Mask x,int t){return ((x>>t)|(x<<(19-t)))&full;}
struct Row{
    Mask zero,one;
    Mask two()const{return full^zero^one;}
    int operator()(int i)const{return ((one>>i)&1)+2*((two()>>i)&1);}
};
int matches(const Row&a,const Row&b,int d){
    return std::popcount((a.zero&rotate(b.zero,d))|(a.one&rotate(b.one,d))|(a.two()&rotate(b.two(),d)));
}
bool key(const Row&r,bool complement,Key&k){
    k=0;
    for(int s=1;s<=9;s++){
        int h=matches(r,r,s);
        if(h>12)return false;
        k=(k<<4)|(complement?12-h:h);
    }
    return true;
}
template<class F>
void rows(int smallCount,int smallColor,int nextCount,int nextColor, F fn){
    for(Mask small=1;small<full;small++){
        if(std::popcount(small)!=smallCount)continue;
        bool canonical=true;
        for(int s=1;s<19;s++)if(rotate(small,s)<small){canonical=false;break;}
        if(!canonical)continue;
        Mask others=full^small;
        for(Mask next=others;next;next=(next-1)&others){
            if(std::popcount(next)!=nextCount)continue;
            Mask colors[3];
            colors[smallColor]=small;colors[nextColor]=next;colors[3-smallColor-nextColor]=others^next;
            fn(Row{colors[0],colors[1]});
        }
    }
}
void verify(const std::string& s){
    for(int d=1;d<38;d++){
        std::array<int,3> diff{};
        for(int i=0;i<38;i++){
            int h=(s[i]-s[(i+d)%38]+3)%3;
            diff[h]++;diff[(3-h)%3]++;
        }
        if(diff!=std::array<int,3>{24,26,26})std::abort();
    }
    for(int i=0;i<3;i++)if(std::count(s.begin(),s.end(),'0'+i)!=(i?13:12))std::abort();
}
int main(){
    struct Entry{Key k;Row row;};
    std::vector<Entry> us;
    long long U=0,V=0,hits=0,rotations=0;
    rows(4,0,7,1,[&](Row r){U++;Key k;if(key(r,false,k))us.push_back({k,r});});
    std::sort(us.begin(),us.end(),[](Entry a,Entry b){return a.k<b.k;});
    std::cout<<"U necklaces="<<U<<" eligible="<<us.size()<<std::endl;
    rows(5,2,6,1,[&](Row v){
        V++;Key k;if(!key(v,true,k))return;
        auto first=std::lower_bound(us.begin(),us.end(),k,[](Entry a,Key b){return a.k<b;});
        for(;first!=us.end()&&first->k==k;first++){
            hits++;const auto u=first->row;
            std::array<int,19> corr;
            for(int s=0;s<19;s++)corr[s]=matches(u,v,s);
            for(int c=0;c<19;c++){
                rotations++;
                if(corr[c]!=6)continue;
                bool ok=true;
                for(int s=1;s<=9;s++)if(corr[(c+s)%19]+corr[(c-s+19)%19]!=12){ok=false;break;}
                if(!ok)continue;
                std::string word;
                for(int i=0;i<38;i++)word+=char('0'+(i%2?v((i+c)%19):u(i%19)));
                verify(word);
                std::string other=word;
                for(char& x:other) x=char('0'+(3-(x-'0'))%3);
                std::ofstream("witness38.txt")<<word<<"\n"<<other<<std::endl;
                std::cout<<"VERIFIED WITNESS "<<word<<"\n"<<other<<std::endl;
                std::exit(0);
            }
        }
    });
    std::cout<<"EXHAUSTED all conjugate pairs: U="<<U<<" V="<<V
             <<" compatible rows="<<hits<<" relative shifts="<<rotations<<std::endl;
}
