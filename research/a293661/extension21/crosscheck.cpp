#include <algorithm>
#include <array>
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
using Half = std::uint64_t;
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
using Block = std::vector<std::vector<Half>>;
Block halfFrom(int len,int mod,U K,int initial,bool backward){
    int inv=1;while((8*inv)%mod!=1)inv++;
    Block row(mod);
    row[initial].push_back(0);
    for(int t=0;t<len;t++){
        Block next(mod);
        for(int r=0;r<mod;r++)if(!row[r].empty())for(int dig:{1,3,5,7}){
            const int f=int(K%mod)*dig;
            int s=backward?inv*(r+f)%mod:(8*r-f+8*mod)%mod;
            if(std::gcd(s,mod)!=1)continue;
            auto& out=next[s];
            if(backward)for(auto word:row[r])out.push_back(word+(U(dig)<<(3*t)));
            else for(auto word:row[r])out.push_back(8*word+dig);
        }
        row.swap(next);
    }
    return row;
}
int min3(Half x,int len){
    int best=511;
    for(int i=0;i+3<=len;i++){best=std::min(best,int(x&511));x>>=3;}
    return best;
}
int main(int argc,char** argv){
    int low=argc>1?std::stoi(argv[1]):20,high=argc>2?std::stoi(argv[2]):21;
    if(low<6 || high>21 || low>high)throw std::runtime_error("valid lengths: 6..21");
    std::vector<unsigned> primes;
    for(unsigned p=3;p<128;p++)if(primeByDivision(p))primes.push_back(p);
    for(int n=low;n<=high;n++){
        const U K=(U(1)<<(3*n))-1;
        int mod=1,count=0;
        if(n>=4)for(int p:primes)if(K%p!=0){mod*=p;if(++count==2)break;}

        std::set<U> found,reference;
        U labelled=0,canonical=0;
        auto rot=[&](U x){return x/8+(x%8)*(U(1)<<(3*n-3));};
        for(int i=0;i<mod;i++)if(std::gcd(i,mod)==1){
          auto left=halfFrom(n/2,mod,K,i,false), right=halfFrom(n-n/2,mod,K,i,true);
          for(int j=0;j<mod;j++){
            const auto& a=left[j];const auto& b=right[j];
            if(a.empty()||b.empty())continue;
            labelled+=U(a.size())*b.size();
            // Every internal three-digit substring must be at least the first
            // three digits of a lexicographically minimal cyclic representative.
            std::array<std::vector<Half>,512> byMinimum;
            for(Half w:b)byMinimum[min3(w,n-n/2)].push_back(w);
            std::vector<int> minima;
            for(int h=0;h<512;h++)if(!byMinimum[h].empty())minima.push_back(h);
            for(U v:a){
              int first=v>>(3*(n/2-3));if(min3(v,n/2)<first)continue;
              for(int h:minima)if(h>=first)for(U w:byMinimum[h]){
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
