// Independent decimal implementation for targeted witness checks. Decimal groups
// are traversed from low to high, with arbitrarily many 3-digit blocks for a
// 128-bit input.  The source of the recurrence contains no main-scan tables.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
using W=unsigned __int128;
using U=uint64_t;
int main(int argc,char**argv) {
    if(argc!=6){std::cerr<<"replay TRANSITIONS A B C D\n";return 2;}
    std::array<W,4> state{};
    for(unsigned j=0;j<4;++j)
        for(char c:std::string(argv[j+2])){
            unsigned dig=c-'0';
            if(dig>9 || state[j]>(~W(0)-dig)/10)throw std::runtime_error("invalid digit or overflow");
            state[j]=state[j]*10+dig;
        }
    unsigned stripped[1000],scales[1000];
    for(unsigned v=0;v<1000;++v) {
        unsigned val=0,k=1,steps[]={100,10,1};
        for(auto unit:steps) if(unsigned digit=v/unit%10){val=10*val+digit;k*=10;}
        stripped[v]=val;scales[v]=k;
    }
    for(U steps=std::stoull(argv[1]);steps;--steps) {
        W n=0;
        for(W v:state)if(__builtin_add_overflow(n,v,&n))throw std::runtime_error("sum overflow");
        W y=0,mult=1;
        while(n){
            W q=n/1000;unsigned rem=n-q*1000;
            y+=mult*stripped[rem];
            if(q)mult*=scales[rem];
            n=q;
        }
        state={state[1],state[2],state[3],y};
    }
    for(auto n:state) {
        std::string text;
        do {text.push_back('0'+unsigned(n%10));n/=10;}while(n);
        std::reverse(text.begin(),text.end());
        std::cout<<text<<' ';
    }
    std::cout<<'\n';
}
