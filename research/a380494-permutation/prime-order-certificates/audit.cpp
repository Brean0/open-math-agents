#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
struct Bound { U stop; unsigned other; U witness; };
unsigned digit_sum(U n) {
    unsigned s=0;
    while(n){s+=n%10;n/=10;}
    return s;
}

// Forward counts for residues and digit sums of positive integers strictly below N.
// State 'less' counts prefixes lexicographically smaller than the matching prefix of N.
std::vector<U> histogram(unsigned d, U N) {
    std::string digits=std::to_string(N);
    const unsigned length=digits.size(), width=9*length+1;
    if(length>17)throw std::runtime_error("integer counter would need a new size bound");
    std::vector<U> less(d*width), next(d*width);
    unsigned tight_rem=0,tight_sum=0, processed=0;
    for(char c:digits){
        unsigned limit=c-'0';
        std::fill(next.begin(),next.end(),0);
        for(unsigned r=0;r<d;r++){
            const U* old=&less[r*width];
            for(unsigned v=0;v<10;v++){
                U* add=&next[((10*r+v)%d)*width+v];
                for(unsigned s=0;s<=9*processed;s++)add[s]+=old[s];
            }
        }
        for(unsigned v=0;v<limit;v++)next[((tight_rem*10+v)%d)*width+tight_sum+v]++;
        tight_rem=(tight_rem*10+limit)%d;tight_sum+=limit;
        processed++;less.swap(next);
    }
    less.resize(width);
    if(N)less[0]--;
    return less;
}

bool prime(unsigned n){
    if(n<2)return false;
    for(unsigned d=2;d<=n/d;d++)if(n%d==0)return false;
    return true;
}

void ensure(bool b,const char *text){if(!b)throw std::runtime_error(text);}
int main(int argc,char **argv){
    std::ifstream in(argc>1 ? argv[1] : "bounds.tsv");
    std::map<unsigned,std::map<unsigned,Bound>> data;
    unsigned p,d,e;U threshold,witness;
    while(in>>p>>d>>threshold>>e>>witness){
        ensure(!data[p].count(d),"duplicate driver");
        data[p][d]={threshold,e,witness};
    }
    ensure(in.eof() && !data.empty(),"bad certificate");
    for(unsigned m=2;m<=13;m++) for(unsigned n:{99u,1999u,12001u}){
        auto h=histogram(m,n);
        std::vector<U> direct(h.size());
        for(unsigned k=m;k<n;k+=m)direct[digit_sum(k)]++;
        ensure(h==direct,"digit counter disagrees with direct counts");
    }
    for(const auto &[p,rows]:data){
        ensure(prime(p) && p>2 && rows.count(2) && !rows.count(p),"invalid starting or stopping driver");
        for(const auto &[d,b]:rows){
            auto [L,e,V]=b;
            ensure(d>=2 && L>=2 && V>0,"invalid row");
            unsigned divisor=e?e:d;
            ensure(divisor>=2 && V%divisor==0 && digit_sum(V)==p-1,"invalid barrier witness");
            auto H=histogram(d,L);
            if(e){
                U required=V/e+1;
                unsigned s=e-1;
                ensure(s<H.size(),"impossible successor sum");
                U guaranteed=H[s]+(L%d==0 && digit_sum(L)==s);
                ensure(guaranteed>=required,"inadequate successor count");
            }else ensure(V<=L,"insufficient direct bound");
            for(unsigned s=1;s<H.size();s++)if(H[s] && s!=p-1)
                ensure(rows.count(s+1),"unlisted reachable driver");
        }
        std::cout<<"p="<<p<<" checked "<<rows.size()<<" drivers; possible larger prime predecessors:";
        unsigned count=0;
        for(auto &[d,b]:rows)if(d>p && prime(d)){std::cout<<" "<<d;count++;}
        if(!count)std::cout<<" none";
        std::cout<<"\n";
    }
}
