#include <algorithm>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Big = unsigned __int128;
using Half = std::uint32_t;
using Bins = std::vector<std::vector<std::vector<Half>>>;

bool primeByDivision(U n) {
    if(n<2)return false;
    for(U i=2;i<=n/i;i++)if(n%i==0)return false;
    return true;
}
bool fermatThree(U n) {
    U x=1,a=3,exp=n-1;
    for(;exp;exp/=2,a=Big(a)*a%n)if(exp%2)x=Big(x)*a%n;
    return x==1;
}
Bins halves(int len,int mod,U K){
    Bins bins(mod,std::vector<std::vector<Half>>(mod));
    for(int initial=0;initial<mod;initial++)if(std::gcd(initial,mod)==1){
        std::vector<std::vector<Half>> layer(mod);
        layer[initial].push_back(0);
        for(int t=0;t<len;t++){
            std::vector<std::vector<Half>> next(mod);
            for(int r=0;r<mod;r++)if(!layer[r].empty())for(int dig:{1,3,5,7}){
                int s=(8*r-(K%mod)*dig+8*mod)%mod;
                if(std::gcd(s,mod)!=1)continue;
                auto& out=next[s];
                for(auto word:layer[r])out.push_back(8*word+dig);
            }
            layer.swap(next);
        }
        bins[initial].swap(layer);
    }
    return bins;
}
int main(){
    std::vector<unsigned> primes;
    for(unsigned p=3;p<128;p++)if(primeByDivision(p))primes.push_back(p);
    for(int n=2;n<=19;n++){
        const U K=(U(1)<<(3*n))-1;
        int mod=1,count=0;
        if(n>=4)for(int p:primes)if(K%p!=0){mod*=p;if(++count==2)break;}
        auto left=halves(n/2,mod,K),right=halves(n-n/2,mod,K);
        std::set<U> found,reference;
        U labelled=0,canonical=0;
        auto rot=[&](U x){return x/8+(x%8)*(U(1)<<(3*n-3));};
        for(int i=0;i<mod;i++)for(int j=0;j<mod;j++){
            const auto& a=left[i][j];const auto& b=right[j][i];
            labelled+=U(a.size())*b.size();
            for(U v:a)for(U w:b){
                U x=(v<<(3*(n-n/2)))+w, y=x;
                int period=0;
                do{y=rot(y);period++;}while(y>x);
                if(y<x||period!=n)continue;
                canonical++;
                bool good=true;
                do{
                    for(auto p:primes)if(y!=p && y%p==0){good=false;break;}
                    if(!good)break;
                    y=rot(y);
                }while(y!=x);
                if(!good)continue;
                do{
                    if(!fermatThree(y)){good=false;break;}
                    y=rot(y);
                }while(y!=x);
                if(!good)continue;
                do{
                    if(!primeByDivision(y)){good=false;break;}
                    y=rot(y);
                }while(y!=x);
                if(!good)continue;
                do{found.insert(y);y=rot(y);}while(y!=x);
            }
        }
        for(auto& file:std::filesystem::directory_iterator(".")){
            auto name=file.path().filename().string();
            if(!name.starts_with("cycle-"+std::to_string(n)+"-")||!name.ends_with(".txt"))continue;
            std::ifstream f(file.path());U x;while(f>>x)reference.insert(x);
        }
        if(found!=reference)throw std::runtime_error("independent term mismatch at "+std::to_string(n));
        std::cout<<"CROSSCHECK n="<<n<<" product_sieve="<<mod<<" labelled="<<labelled
            <<" primitive_survivors="<<canonical<<" terms="<<found.size()<<std::endl;
    }
}
