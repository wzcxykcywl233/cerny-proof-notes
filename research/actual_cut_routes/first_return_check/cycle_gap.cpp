// Check actual first losses on a unary physical cycle, with arbitrary return coloring.
// A coloring of N physical points fixes R, and each earlier translate of R is a transversal.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using Mask = std::uint64_t;
int pop(Mask x) { return __builtin_popcountll(x); }
int bit(Mask x) { return __builtin_ctzll(x); }
struct Instance {
    int n,r,d;
    Mask live, core, bad;
    std::vector<Mask> edge, domain;
    std::vector<int> colors, hits;
    bool cap;
    Mask shift(Mask s) const { return ((s<<1)&live)|(s>>(n-1)); }
    Instance(int size,Mask start,int depth,bool limited=false): n(size),r(pop(start)),d(depth),
        live((Mask(1)<<n)-1),core(start),bad(start),edge(n),domain(n),colors(n,-1),hits(r),cap(limited) {
        Mask current=core;
        for (int j=0;j<d;++j) {
            for (Mask t=current;t;t&=t-1) edge[bit(t)] |= current^(Mask(1)<<bit(t));
            current=shift(current);
        }
        bad=current;
    }
    bool complete(Mask left) {
        if (!left) return true;
        int best=-1, length=r+1, degree=-1;
        for (Mask t=left;t;t&=t-1) {
            int x=bit(t), count=pop(domain[x]), deg=pop(edge[x]&left);
            if (!count) return false;
            if (count<length||(count==length&&deg>degree)) {best=x; length=count; degree=deg;}
        }
        Mask remain=left^(Mask(1)<<best);
        for (Mask opts=domain[best];opts;opts&=opts-1) {
            Mask color=opts&-opts, changed=0;
            int increment=(bad>>best)&1, label=bit(color);
            if(cap && increment && hits[label]>=2) continue;
            hits[label]+=increment;
            for (Mask t=edge[best]&remain;t;t&=t-1) {
                int y=bit(t);
                if (domain[y]&color) {changed|=Mask(1)<<y; domain[y]^=color;}
            }
            colors[best]=bit(color);
            if (complete(remain)) return true;
            hits[label]-=increment;
            for (Mask t=changed;t;t&=t-1) domain[bit(t)]|=color;
        }
        colors[best]=-1;
        return false;
    }
    bool solve() {
        if(pop(core&bad)>r-2) return false;
        Mask present=0, all_colors=(Mask(1)<<r)-1;
        std::vector<Mask> bas(n,all_colors);
        int i=0;
        for(Mask t=core;t;t&=t-1,++i) {
            int x=bit(t); Mask c=Mask(1)<<i;
            colors[x]=i;
            if((bad>>x)&1) {present|=c; ++hits[i];}
            for(Mask p=edge[x]&~core;p;p&=p-1) bas[bit(p)]&=~c;
        }
        auto missing=all_colors&~present;
        for(Mask a=missing;a;a&=a-1) {
            Mask x=a&-a;
            for(Mask b=a^x;b;b&=b-1) {
                domain=bas;
                Mask omitted=x|(b&-b);
                for(Mask z=bad;z;z&=z-1) domain[bit(z)]&=~omitted;
                if(complete(live&~core)) return true;
            }
        }
        return false;
    }
};
int main(int argc,char**argv) {
    int lower=argc>1?std::atoi(argv[1]):5,upper=argc>2?std::atoi(argv[2]):18;
    bool limited=argc>3 && std::atoi(argv[3]);
    for(int n=lower;n<=upper;++n) {
        std::uint64_t tested=0, successes=0;
        int topSlack=-999;
        for(Mask mask=1;mask<(Mask(1)<<n);mask+=2) {
            int r=pop(mask), e=n-r;
            if(r<3||e<2) continue;
            Instance base(n,mask,0);
            Mask m=base.shift(mask);
            while(m>mask) m=base.shift(m);
            if(m<mask)continue;
            // Strictly test d>e/2+1. A valid table at larger d has earlier
            // transversals but can first lose two colors only at the chosen d.
            for(int d=e/2+2;d<=e+1;++d) {
                Instance test(n,mask,d,limited);
                ++tested;
                if(!test.solve())continue;
                ++successes;
                int score=2*d-e;
                if(score>topSlack) {
                    topSlack=score;
                    std::cout<<"witness "<<n<<" "<<r<<" "<<d<<" "<<mask<<" colors";
                    for(int z:test.colors)std::cout<<" "<<z;
                    std::cout<<std::endl;
                }
            }
        }
        std::cout<<"summary "<<n<<" "<<tested<<" "<<successes<<" "<<topSlack<<std::endl;
    }
}
