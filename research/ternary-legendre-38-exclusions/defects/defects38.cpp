#define main multiplier_search_main
#include "compress38.cpp"
#undef main
#include <chrono>
#include <cstring>
#include <functional>
#include <numeric>
#include <tuple>

using Clock=std::chrono::steady_clock;
std::chrono::time_point<Clock> ends;
long long callbacks=0, inspected=0, decompressed=0;
int currentChunk=0,startChunk=0;
void checkTime(){
    if(Clock::now()>=ends){
        std::cout<<"WALL-TIME CAP at chunk "<<currentChunk<<" (resume repeats unfinished chunk)"<<std::endl;
        std::exit(0);
    }
}
using FullSig=std::array<signed char,18>;
struct Compressed{
    M phase[3]={},equal=0;
    std::array<unsigned char,19> values{};
    void put(int i,int s){
        values[i]=s;phase[s%3]|=M(1)<<i;if(s<3)equal|=M(1)<<i;
    }
    void erase(int i,int s){
        phase[s%3]^=M(1)<<i;if(s<3)equal^=M(1)<<i;
    }
    FullSig signature()const{
        FullSig s;
        for(int d=1;d<=9;d++){
            M q[3];for(int c=0;c<3;c++)q[c]=rotate(phase[c],d);
            const M e2=rotate(equal,d),one=equal^e2,both=equal&e2;
            int w[3];
            for(int r=0;r<3;r++){
                M match=(phase[0]&q[r])|(phase[1]&q[(r+1)%3])|(phase[2]&q[(r+2)%3]);
                w[r]=std::popcount(match)-3*std::popcount(match&one)+3*std::popcount(match&both);
            }
            s[2*d-2]=w[0]-w[2];s[2*d-1]=w[1]-w[2];
        }
        return s;
    }
    uint64_t encode()const{
        uint64_t n=0;for(int i=18;i>=0;i--)n=6*n+values[i];return n;
    }
    static Compressed decode(uint64_t a){
        Compressed c;for(int i=0;i<19;i++){c.put(i,a%6);a/=6;}return c;
    }
    Base liftBase()const{
        Base b;for(int i=0;i<19;i++)b.v[i]=values[i];b.setMasks();return b;
    }
};
FullSig other(FullSig s){
    for(int j=0;j<18;j+=2){s[j]=-4-s[j];s[j+1]=-s[j+1];}return s;
}
uint64_t hashSig(const FullSig& s){
    uint64_t h=0xcbf29ce484222325ULL;
    for(auto x:s)h=(h^static_cast<unsigned char>(x))*0x100000001b3ULL;
    return h;
}
void testPair(const Compressed& x,const Compressed& y){
    inspected++;
    Base a=x.liftBase(),b=y.liftBase();
    if(std::popcount(a.mixed)>std::popcount(b.mixed))std::swap(a,b);
    std::unordered_map<GKey,M,Hash> cache;
    a.orientations([&](M g){cache.emplace(a.signature(g),g);});
    b.orientations([&](M g){
        if((++decompressed & ((1<<18)-1))==0)checkTime();
        auto target=b.signature(g);for(auto& v:target)v=-v;
        auto hit=cache.find(target);if(hit==cache.end())return;
        auto A=a.lift(hit->second),B=b.lift(g);verify(A,B);
        std::ofstream("witness38.txt")<<A<<'\n'<<B<<std::endl;
        std::cout<<"VERIFIED WITNESS length 38 at chunk "<<currentChunk<<"\n"<<A<<"\n"<<B<<std::endl;
        std::exit(0);
    });
}

struct Pattern{std::array<int,3> value;int n0,n1,n2,eq;bool canonical;};
struct Generator{
    std::array<std::array<int,3>,6> orb{};
    std::array<std::vector<Pattern>,2> patterns;
    // Target the last orbit by its exact required contents.
    std::array<std::array<std::vector<Pattern>,343*4>,2> final;
    Generator(){
        M marked=1;int j=0;
        for(int i=1;i<19;i++)if(!(marked&(M(1)<<i))){
            int a=i;for(int k=0;k<3;k++){orb[j][k]=a;marked|=1u<<a;a=a*7%19;}j++;
        }
        for(int a=0;a<6;a++)for(int b=0;b<6;b++)for(int c=0;c<6;c++){
            Pattern p{{a,b,c},0,0,0,0,true};
            int cnt[3]={};for(int v:{a,b,c}){
                if(v<3){cnt[v]+=2;p.eq++;}
                else for(int t=0;t<3;t++)cnt[t]+=(t!=v-3);
            }
            p.n0=cnt[0];p.n1=cnt[1];p.n2=cnt[2];
            p.canonical=std::array<int,3>{a,b,c}<=std::array<int,3>{b,c,a}
                       && std::array<int,3>{a,b,c}<=std::array<int,3>{c,a,b};
            int bad=(a!=b || b!=c);
            patterns[bad].push_back(p);
            final[bad][((p.n0*7+p.n1)*7+p.n2)*4+p.eq].push_back(p);
        }
    }
    template<class F> void run(int badMask,int singleton,int targetEq,bool canon,F fn)const{
        std::array<int,6> order{};
        std::iota(order.begin(),order.end(),0);
        std::stable_sort(order.begin(),order.end(),[=](int a,int b){return (badMask>>a&1)<(badMask>>b&1);});
        int firstBad=6-std::popcount(unsigned(badMask));
        Compressed w;w.put(0,singleton);
        int avail[3]={12,13,13};
        if(singleton<3)avail[singleton]-=2;
        else for(int c=0;c<3;c++)avail[c]-=c!=singleton-3;
        auto rec=[&](auto&& self,int level,int n0,int n1,int n2,int neq)->void{
            if(neq<0 || neq>3*(6-level))return;
            if(level==6){
                if(!n0&&!n1&&!n2&&!neq){
                    if((++callbacks&16383)==0)checkTime();
                    fn(w);
                }
                return;
            }
            int which=order[level],bad=badMask>>which&1;
            bool last=level==5;
            if(last && (n0>6||n1>6||n2>6||neq>3))return;
            const auto& opts=last ? final[bad][((n0*7+n1)*7+n2)*4+neq] : patterns[bad];
            for(auto& p:opts){
                if(p.n0>n0 || p.n1>n1 || p.n2>n2 || p.eq>neq)continue;
                if(canon && level==firstBad && !p.canonical)continue;
                for(int k=0;k<3;k++)w.put(orb[which][k],p.value[k]);
                self(self,level+1,n0-p.n0,n1-p.n1,n2-p.n2,neq-p.eq);
                for(int k=0;k<3;k++)w.erase(orb[which][k],p.value[k]);
            }
        };
        rec(rec,0,avail[0],avail[1],avail[2],targetEq-int(singleton<3));
    }
};
struct Entry { uint64_t hash,word; };
int main(int argc,char** argv){
    int duration=argc>1?std::stoi(argv[1]):9000;
    ends=Clock::now()+std::chrono::seconds(duration);
    if(argc>2)startChunk=std::stoi(argv[2]);else{std::ifstream f("defects38.checkpoint");f>>startChunk;}
    std::ofstream("defects38.pid")<<getpid()<<'\n';
    std::cout<<"START pid="<<getpid()<<" seed=none (lexicographic exact search) wall_seconds="
             <<duration<<" resume="<<startChunk<<std::endl;
    Generator gen;
    const std::vector<std::pair<int,int>> families={{0,1},{1,1},{0,2},{1,2},{2,2},{0,3},{1,3},{2,3},{2,4}};
    for(auto [l,r]:families)for(int eq=0;eq<=(l==r?6:12);eq++){
        int chunks=0;
        for(unsigned mask=0;mask<64;mask++)if(std::popcount(mask)==r)chunks+=6;
        if(currentChunk+chunks<=startChunk){currentChunk+=chunks;continue;}
        checkTime();
        std::vector<Entry> table;
        for(int mask=0;mask<64;mask++)if(std::popcount(unsigned(mask))==l)
            for(int z=0;z<6;z++)gen.run(mask,z,eq,true,[&](const Compressed& c){
                table.push_back({hashSig(c.signature()),c.encode()});});
        std::sort(table.begin(),table.end(),[](const Entry&a,const Entry&b){return a.hash<b.hash;});
        std::cout<<"FAMILY bad="<<l<<'+'<<r<<" eq_left="<<eq<<" stored="<<table.size()
                 <<" next_chunk="<<currentChunk<<" hits_so_far="<<inspected<<std::endl;
        for(int mask=0;mask<64;mask++)if(std::popcount(unsigned(mask))==r)
            for(int z=0;z<6;z++){
                if(currentChunk>=startChunk && !table.empty()){
                    checkTime();
                    gen.run(mask,z,12-eq,false,[&](const Compressed& c){
                        auto target=other(c.signature());uint64_t key=hashSig(target);
                        auto it=std::lower_bound(table.begin(),table.end(),key,[](const Entry&a,uint64_t b){return a.hash<b;});
                        while(it!=table.end() && it->hash==key){
                            auto left=Compressed::decode(it->word);
                            if(left.signature()==target)testPair(left,c);
                            ++it;
                        }
                    });
                }
                currentChunk++;
                if(currentChunk>startChunk){
                    {std::ofstream f("defects38.checkpoint.tmp");f<<currentChunk<<'\n';}
                    std::rename("defects38.checkpoint.tmp","defects38.checkpoint");
                }
            }
    }
    std::cout<<"EXHAUSTED all scheduled families; compressed matches="<<inspected
             <<" queried orientation masks="<<decompressed<<std::endl;
}
