#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unistd.h>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;
using Clock = std::chrono::steady_clock;
constexpr int alphabet[4]{1,3,5,7};

int mobius(int v) {
    int sign=1;
    for(int p=2;p*p<=v;p++)if(v%p==0){
        v/=p;sign=-sign;if(v%p==0)return 0;
    }
    return v>1?-sign:sign;
}
U primitiveCount(int n){
    std::int64_t s=0;
    for(int d=1;d<=n;d++)if(n%d==0)s+=mobius(d)*std::int64_t(U(1)<<(2*n/d));
    if(s%n)std::abort();return s/n;
}
bool properMultiple(U x,U p){return x!=p && x%p==0;}
bool smallFactor(U v){
    return properMultiple(v,3)||properMultiple(v,5)||properMultiple(v,7)||
        properMultiple(v,11)||properMultiple(v,13)||properMultiple(v,17)||
        properMultiple(v,19)||properMultiple(v,23)||properMultiple(v,29)||
        properMultiple(v,31)||properMultiple(v,37)||properMultiple(v,41)||
        properMultiple(v,43)||properMultiple(v,47)||properMultiple(v,53)||
        properMultiple(v,59)||properMultiple(v,61)||properMultiple(v,67)||
        properMultiple(v,71)||properMultiple(v,73)||properMultiple(v,79)||
        properMultiple(v,83)||properMultiple(v,89)||properMultiple(v,97);
}
// A failed strong probable-prime test is a one-sided certificate of compositeness.
bool passesBase2(U n){
    unsigned s=std::countr_zero(n-1);U d=(n-1)>>s, cur=2%n, x=1;
    while(d){
        if(d&1)x=Wide(x)*cur%n;
        d>>=1;if(d)cur=Wide(cur)*cur%n;
    }
    if(x==1||x==n-1)return true;
    for(unsigned i=1;i<s;i++){x=Wide(x)*x%n;if(x==n-1)return true;}
    return false;
}
bool provenPrime(U n){
    if(n<2)return false;
    if(n%2==0)return n==2;
    for(U d=3;d<=n/d;d+=2)if(n%d==0)return false;
    return true;
}
struct Counts {
    U visited=0,small=0,mr=0,trial=0,success=0;
    friend std::ostream& operator<<(std::ostream& o,const Counts& c){
        return o<<c.visited<<' '<<c.small<<' '<<c.mr<<' '<<c.trial<<' '<<c.success;
    }
    friend std::istream& operator>>(std::istream& in,Counts& c){
        return in>>c.visited>>c.small>>c.mr>>c.trial>>c.success;
    }
};
struct Search{
    int n, q, K, split, digits[22]{}, next[11][4]{};
    U allbits;
    unsigned unit=0,resume=0;
    Counts counts;
    Clock::time_point deadline, lastReport;
    std::string chk;
    Search(int len,Clock::time_point end):n(len),q(len%2?3:len%4==2?5:0),K(0),
        split(std::min(len,5)),allbits((U(1)<<(3*len))-1),deadline(end),
        lastReport(Clock::now()),chk("checkpoint-"+std::to_string(n)+".txt"){
        if(q){
            K=int(allbits%q);
            if(!K)std::abort();
            for(int r=1;r<q;r++)for(int a=0;a<4;a++)next[r][a]=(8*r-K*alphabet[a]+8*q)%q;
        }
        std::ifstream f(chk);if(f && !(f>>resume>>counts))throw std::runtime_error("invalid checkpoint");
    }
    // For n=20 the full Lyndon recursion avoids multiplying its prefix work by
    // 16 residue states modulo 17. At n=21 use the two-state modulo-3 sieve.
    // Traces count all closed labelled walks; every repeated divisor-length block
    // has exactly one closed residue assignment, because 8^e-1 is invertible mod q.
    U screenedCount()const{
        if(!q)return primitiveCount(n);
        std::int64_t total=0;
        for(int e=1;e<=n;e++)if(n%e==0){
            U trace=0;
            for(int start=1;start<q;start++){
                std::array<U,11> ways{};ways[start]=1;
                for(int j=0;j<e;j++){
                    std::array<U,11> tmp{};
                    for(int r=1;r<q;r++)for(int a=0;a<4;a++)
                        if(next[r][a])tmp[next[r][a]]+=ways[r];
                    ways=tmp;
                }
                trace+=ways[start];
            }
            total+=mobius(n/e)*std::int64_t(trace);
        }
        if(total%n)std::abort();return total/n;
    }
    void candidate(U x){
        counts.visited++;
        U v=x;
        for(int i=0;i<n;i++){
            if(smallFactor(v)){counts.small++;return;}
            v=((v<<3)&allbits)|(v>>(3*n-3));
        }
        if(v!=x)std::abort();
        for(int i=0;i<n;i++){
            if(!passesBase2(v)){counts.mr++;return;}
            v=((v<<3)&allbits)|(v>>(3*n-3));
        }
        std::vector<U> cycle;
        for(int i=0;i<n;i++){
            if(!provenPrime(v)){counts.trial++;return;}
            cycle.push_back(v);v=((v<<3)&allbits)|(v>>(3*n-3));
        }
        auto canonical=*std::min_element(cycle.begin(),cycle.end());
        if(canonical!=x || cycle.size()!=size_t(n))std::abort();
        std::string file="cycle-"+std::to_string(n)+"-"+std::to_string(x)+".txt";
        std::ofstream f(file+".new");
        for(U p:cycle)f<<p<<'\n';f.close();
        std::filesystem::rename(file+".new",file);
        counts.success++;
        std::cout<<"CERTIFIED length="<<n<<" least="<<x<<" octal="<<std::oct<<x<<std::dec<<" terms="<<n<<std::endl;
    }
    void save(){
        {std::ofstream f(chk+".new");f<<unit<<' '<<counts<<'\n';}
        std::filesystem::rename(chk+".new",chk);
    }
    // Fredricksen-Kessler-Maiorana recursion restricted to Lyndon words.
    // Repeating the current least-period prefix leaves the period unchanged;
    // increasing its next letter replaces the period by the full current length.
    void recurse(int t,int period,U x,int residue,int start,bool chunks=true){
        if(chunks && t==split+1){
            unsigned current=unit++;
            if(current>=resume){
                recurse(t,period,x,residue,start,false);
                if((unit&15u)==0)save();
                if(Clock::now()-lastReport>std::chrono::seconds(90)){
                    save();std::cout<<"PROGRESS length="<<n<<" next_chunk="<<unit<<" screened="<<counts.visited<<std::endl;
                    lastReport=Clock::now();
                }
                if(Clock::now()>=deadline){save();std::cout<<"TIME_LIMIT length="<<n<<" next_chunk="<<unit<<std::endl;std::exit(0);}
            }
            return;
        }
        if(t>n){
            if(period==n && residue==start)candidate(x);
            return;
        }
        int first=digits[t-period];
        for(int a=first;a<4;a++){
            int r=q?next[residue][a]:0;
            if(q && !r)continue;
            digits[t]=a;
            recurse(t+1,a==first?period:t,(x<<3)|alphabet[a],r,start,chunks);
        }
    }
    void run(){
        for(int r=q?1:0;r<(q?q:1);r++)recurse(1,1,0,r,r);
        const auto should=screenedCount(), all=primitiveCount(n);
        if(should!=counts.visited||counts.visited!=counts.small+counts.mr+counts.trial+counts.success||unit<resume)
            throw std::runtime_error("coverage/accounting mismatch at "+std::to_string(n));
        save();
        std::string file="complete-"+std::to_string(n)+".txt";
        {std::ofstream f(file+".new");f<<n<<' '<<all<<' '<<all-should<<' '<<counts<<'\n';}
        std::filesystem::rename(file+".new",file);
        std::cout<<"COMPLETE n="<<n<<" primitive="<<all<<" residue_rejected="<<all-should
            <<" passed_residue="<<counts.visited<<" divisor_rejected="<<counts.small
            <<" base2_rejected="<<counts.mr<<" trial_rejected="<<counts.trial
            <<" cycles="<<counts.success<<" terms="<<n*counts.success<<std::endl;
    }
};
int main(int argc,char**argv){
    int lo=argc>1?std::stoi(argv[1]):20,hi=argc>2?std::stoi(argv[2]):21,seconds=argc>3?std::stoi(argv[3]):14400;
    if(lo<20 || hi>21 || lo>hi || seconds<1)throw std::runtime_error("ranges must lie within 20..21");
    auto deadline=Clock::now()+std::chrono::seconds(seconds);
    std::ofstream("search.pid")<<getpid()<<'\n';
    std::cout<<"START pid="<<getpid()<<" from="<<lo<<" through="<<hi<<" cap_seconds="<<seconds<<std::endl;
    for(int n=lo;n<=hi;n++){
        if(std::filesystem::exists("complete-"+std::to_string(n)+".txt"))continue;
        Search(n,deadline).run();
    }
}
