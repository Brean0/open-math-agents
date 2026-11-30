#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unistd.h>
#include <vector>
using U = uint64_t;
using W = unsigned __int128;
using State = std::array<W,4>;
using Clock = std::chrono::steady_clock;
constexpr U reportedIndex = (U(1)<<33)-1;
constexpr U batchSize = U(1)<<29;
constexpr U sampleMask = (U(1)<<21)-1;
constexpr U sampleTag = 0x10bd7;
constexpr U FNV0=14695981039346656037ULL, FNVprime=1099511628211ULL;
constexpr W maxW=~W(0);

std::string str(W a) {
    std::string out;
    do { out.push_back(char('0'+a%10)); a/=10; } while (a);
    std::reverse(out.begin(),out.end()); return out;
}
W num(const std::string& text) {
    if (text.empty()) throw std::runtime_error("empty integer");
    W n=0;
    for(char c:text) {
        if(c<'0'||c>'9'||n>(maxW-(c-'0'))/10) throw std::runtime_error("invalid 128-bit integer");
        n=n*10+(c-'0');
    }
    return n;
}
std::string show(const State& s) {
    return str(s[0])+" "+str(s[1])+" "+str(s[2])+" "+str(s[3]);
}
struct Chunk { uint16_t digits,scale; };
std::array<Chunk,10000> lut;
void init() {
    lut[0]={0,1};
    for(int i=1;i<10000;++i) {
        auto p=lut[i/10]; int d=i%10;
        lut[i]=d ? Chunk{uint16_t(p.digits*10+d),uint16_t(p.scale*10)} : p;
    }
}
struct Pair { uint32_t digits,scale; };
inline Pair split8(uint32_t x) {
    uint32_t q=x/10000;
    auto a=lut[q], b=lut[x-q*10000];
    return {uint32_t(a.digits)*b.scale+b.digits,uint32_t(a.scale)*b.scale};
}
inline U strip64(U x) {
    if(x<10000) return lut[x].digits;
    if(x<100000000) return split8(x).digits;
    constexpr U base=100000000;
    U q=x/base;
    auto lo=split8(uint32_t(x-q*base));
    if(q<base) return U(split8(uint32_t(q)).digits)*lo.scale+lo.digits;
    U top=q/base;
    auto mid=split8(uint32_t(q-top*base));
    return (U(lut[top].digits)*mid.scale+mid.digits)*lo.scale+lo.digits;
}
W strip128(W x) {
    if(x<=UINT64_MAX) return strip64(U(x));
    W q=x/10000;
    auto lo=lut[U(x-q*10000)];
    return strip128(q)*lo.scale+lo.digits;
}
W reference(W x) {
    W y=0;
    for(char c:str(x)) if(c!='0') y=y*10+(c-'0');
    return y;
}
bool checkedSum(const State& s,W& sum) {
    W a,b;
    return !__builtin_add_overflow(s[0],s[1],&a) &&
           !__builtin_add_overflow(s[2],s[3],&b) &&
           !__builtin_add_overflow(a,b,&sum);
}
bool sampled(U a,U d) { return ((std::rotl(a,9)^d)&sampleMask)==sampleTag; }
struct Hash {
    size_t operator()(const State& s) const {
        U h=FNV0;
        for(W v:s) { h=(h^U(v))*FNVprime; h=(h^U(v>>64))*FNVprime; }
        return h;
    }
};
void selftest() {
    const U prefix[]={1,1,1,1,4,7,13,25,49,94,181,349,673,1297,25};
    State a{1,1,1,1}, b=a;
    for(int i=4;i<200000;++i) {
        W x,y; if(!checkedSum(a,x)||!checkedSum(b,y)) throw std::runtime_error("self-test sum overflow");
        a={a[1],a[2],a[3],strip128(x)}; b={b[1],b[2],b[3],reference(y)};
        if(a!=b || (i<int(std::size(prefix)) && a[3]!=prefix[i])) throw std::runtime_error("prefix mismatch");
    }
    U r=27402904857;
    for(int i=0;i<100000;++i) {
        r=r*6364136223846793005ULL+1; W n=W(r)<<64;
        r=r*6364136223846793005ULL+1; n+=r;
        if(strip128(n)!=reference(n)||strip64(r)!=reference(r)) throw std::runtime_error("digit test failed");
    }
    for(W n:{maxW,W(UINT64_MAX),W(UINT64_MAX)+1, W(10000000000000000ULL),W(100000000),W(10000),W(0)})
        if(strip128(n)!=reference(n)) throw std::runtime_error("digit boundary failed");
    W sum;
    if(checkedSum({maxW,1,0,0},sum)||checkedSum({maxW-3,1,1,2},sum)||
       !checkedSum({maxW-3,1,1,1},sum)||sum!=maxW) throw std::runtime_error("sum overflow test failed");
    std::cout<<"PASS 200000 independent string-defined terms, OEIS prefix, 100000 random 128-bit transformations and overflow boundaries\n";
}
struct Record { U words[9]; };
static_assert(sizeof(Record)==72);
U digest(U old,const Record& r) { for(U w:r.words) old=(old^w)*FNVprime; return old; }
Record pack(U i,const State& s) {
    Record r{{i}}; for(int j=0;j<4;++j){r.words[2*j+1]=U(s[j]);r.words[2*j+2]=U(s[j]>>64);} return r;
}
State unpack(const Record& r) {
    State s; for(int j=0;j<4;++j)s[j]=(W(r.words[2*j+2])<<64)+r.words[2*j+1]; return s;
}
void syncFile(FILE* f) {
    if(fflush(f)!=0||fsync(fileno(f))!=0)throw std::runtime_error("flush/fsync failed");
}
void atomicText(const std::string& name,const std::string& s) {
    auto tmp=name+".tmp"; FILE* f=fopen(tmp.c_str(),"wb"); if(!f)throw std::runtime_error("open checkpoint failed");
    if(fwrite(s.data(),1,s.size(),f)!=s.size())throw std::runtime_error("checkpoint write failed");
    syncFile(f); if(fclose(f)||rename(tmp.c_str(),name.c_str()))throw std::runtime_error("checkpoint rename failed");
}
struct Search {
    U n=0,anchorIndex=0,capacity=1,recordCount=0,lastFresh=0,checksum=FNV0,wideSteps=0;
    State s{1,1,1,1},anchor=s;
    std::unordered_map<State,U,Hash> samples;
    FILE* log=nullptr;
    std::string dir;
    U witnessIndex=0;
    std::string witnessReason;
    explicit Search(std::string directory):dir(std::move(directory)) {
        std::filesystem::create_directories(dir);
        if(std::filesystem::exists(dir+"/witness.txt"))throw std::runtime_error("positive witness already recorded");
        auto cp=dir+"/checkpoint.txt";
        if(std::filesystem::exists(cp)) {
            std::ifstream in(cp); std::string version;
            in>>version>>n>>anchorIndex>>capacity>>recordCount>>lastFresh>>checksum>>wideSteps;
            if(version!="A371916-v1")throw std::runtime_error("unexpected checkpoint version");
            std::string value;
            for(auto *v:{&s,&anchor})for(W& w:*v){in>>value; w=num(value);}
            if(!in||capacity==0||anchorIndex!=capacity-1||n<anchorIndex||n-anchorIndex>=capacity)
                throw std::runtime_error("invalid checkpoint fields");
        }
        auto data=dir+"/sample-states.bin";
        log=fopen(data.c_str(),std::filesystem::exists(data)?"r+b":"w+b");
        if(!log)throw std::runtime_error("cannot open sparse log");
        U h=FNV0,prev=0;
        for(U i=0;i<recordCount;++i) {
            Record r; if(fread(&r,sizeof(r),1,log)!=1)throw std::runtime_error("incomplete sparse log");
            auto v=unpack(r); U ix=r.words[0];
            if(ix<=prev||ix>n||!sampled(U(v[0]),U(v[3]))||!samples.emplace(v,ix).second)
                throw std::runtime_error("invalid historical sample");
            prev=ix; h=digest(h,r);
        }
        if(h!=checksum||lastFresh!=prev) throw std::runtime_error("sparse log checksum mismatch");
        if(ftruncate(fileno(log),off_t(recordCount*sizeof(Record)))||fseeko(log,0,SEEK_END))
            throw std::runtime_error("sparse log recovery failed");
    }
    ~Search(){ if(log)fclose(log); }
    void save() {
        syncFile(log);
        atomicText(dir+"/checkpoint.txt","A371916-v1 "+std::to_string(n)+" "+std::to_string(anchorIndex)+" "+
          std::to_string(capacity)+" "+std::to_string(recordCount)+" "+std::to_string(lastFresh)+" "+
          std::to_string(checksum)+" "+std::to_string(wideSteps)+"\n"+show(s)+"\n"+show(anchor)+"\n");
    }
    bool event(U ix,const State& v) {
        if(v==anchor) {witnessIndex=anchorIndex;witnessReason="Brent";return true;}
        if(!sampled(U(v[0]),U(v[3])))return false;
        auto result=samples.emplace(v,ix);
        if(!result.second){witnessIndex=result.first->second;witnessReason="sample";return true;}
        auto r=pack(ix,v);
        if(fwrite(&r,sizeof(r),1,log)!=1)throw std::runtime_error("sparse-log write failed");
        ++recordCount;lastFresh=ix;checksum=digest(checksum,r);
        return false;
    }
    // In the ordinary loop all four terms and their rolling sum fit in 64 bits.
    // A carry on the subsequent sum returns the exact, already advanced state
    // to the wide loop. No wrapped sum is ever passed to digit deletion.
    void fast(U end,U sum) {
        U a=U(s[0]),b=U(s[1]),c=U(s[2]),d=U(s[3]),ix=n;
        U testD=U(anchor[3]);
        while(ix<end) {
            U y=strip64(sum),remaining=sum-a;
            a=b;b=c;c=d;d=y;++ix;
            if((d==testD||sampled(a,d)) && event(ix,{a,b,c,d}))break;
            if(__builtin_add_overflow(remaining,y,&sum))break;
        }
        n=ix;s={a,b,c,d};
    }
    void advance(U end) {
        while(n<end&&witnessReason.empty()) {
            W total;
            if(!checkedSum(s,total)) {save(); throw std::runtime_error("exact sum exceeds 128 bits; saved pre-transition state");}
            if(total<=UINT64_MAX){fast(end,U(total));continue;}
            ++wideSteps;
            W y=strip128(total); s={s[1],s[2],s[3],y};++n;
            if(event(n,s))break;
        }
    }
    void run(U target,std::time_t deadline) {
        auto start=Clock::now(); U begin=n;
        std::cout<<"BEGIN index "<<n<<" target "<<target<<" utcDeadline "<<deadline<<" pid "<<getpid()<<std::endl;
        while(n<target) {
            U endpoint=anchorIndex+capacity;
            U end=std::min({target,endpoint,((n/batchSize)+1)*batchSize});
            if(n<reportedIndex)end=std::min(end,reportedIndex);
            advance(end);
            if(!witnessReason.empty()) {
                std::string result="WITNESS method="+witnessReason+" first="+std::to_string(witnessIndex)+
                    " second="+std::to_string(n)+" period="+std::to_string(n-witnessIndex)+" state="+show(s)+"\n";
                atomicText(dir+"/witness.txt",result);std::cout<<result<<std::flush;save();return;
            }
            if(n==reportedIndex) {
                State expect{357843375667ULL,2892921314737ULL,5593522982935ULL,9211852437631ULL};
                std::cout<<"PUBLISHED checkpoint "<<n<<" state "<<show(s)<<" match "<<(s==expect)<<std::endl;
                if(s!=expect){save();throw std::runtime_error("reported-checkpoint mismatch");}
            }
            if(n==endpoint) {
                anchor=s;anchorIndex=n;
                if(capacity>UINT64_MAX/2){save();throw std::runtime_error("Brent index limit");}
                capacity*=2;
            }
            double elapsed=std::chrono::duration<double>(Clock::now()-start).count();
            U brent=std::max(capacity/2,n-anchorIndex);
            save();
            std::cout<<"INDEX "<<n<<" fresh "<<lastFresh<<" brent "<<brent<<" anchors "<<recordCount
                     <<" wide "<<wideSteps<<" rate "<<U((n-begin)/std::max(elapsed,1e-9))
                     <<" utc "<<std::time(nullptr)<<" state "<<show(s)<<std::endl;
            if(std::time(nullptr)>=deadline) {std::cout<<"DEADLINE\n";return;}
        }
        std::cout<<"TARGET REACHED "<<n<<std::endl;
    }
};
int main(int argc,char** argv){
    try{
        init();
        if(argc==2&&std::string(argv[1])=="--selftest"){selftest();return 0;}
        if(argc!=4){std::cerr<<"usage: search DIRECTORY TARGET_INDEX UTC_DEADLINE_EPOCH\n";return 2;}
        Search search(argv[1]);search.run(std::stoull(argv[2]),std::stoll(argv[3]));
    }catch(const std::exception& e){std::cerr<<"ERROR "<<e.what()<<std::endl;return 1;}
}
