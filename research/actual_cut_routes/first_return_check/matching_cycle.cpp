// A four-label raw cycle. Both halves are respected by every earlier return.
// The two color bits give independent parity equations with variable prefix length.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
struct Parity {
    std::vector<int> p, h, v;
    explicit Parity(int n):p(n),h(n),v(n){std::iota(p.begin(),p.end(),0);}
    std::pair<int,int> find(int x) const {
        int s=0;
        while(p[x]!=x) {s^=v[x]; x=p[x];}
        return {x,s};
    }
    int diff(int x,int y) const {
        auto a=find(x),b=find(y);
        return a.first==b.first ? (a.second^b.second) : -1;
    }
    bool put(int x,int y,int w) {
        auto a=find(x),b=find(y);
        if(a.first==b.first)return (a.second^b.second)==w;
        if(h[a.first]<h[b.first])std::swap(a,b);
        p[b.first]=a.first; v[b.first]=w^a.second^b.second;
        if(h[a.first]==h[b.first])++h[a.first];
        return true;
    }
};
int main(int argc,char **argv) {
    int small=argc>1?std::atoi(argv[1]):5,large=argc>2?std::atoi(argv[2]):45;
    for(int n=small;n<=large;++n) {
        int best=0;
        for(int a=1;a<n-2;++a)for(int b=a+1;b<n-1;++b)for(int c=b+1;c<n;++c) {
            // one representative per rotation; earlier starts can be translated together
            const std::array<int,4> gap={a,b-a,c-b,n-c};
            bool canonical=true;
            for(int i=1;i<4;++i){
                auto g=gap;std::rotate(g.begin(),g.begin()+i,g.end());
                if(g<gap)canonical=false;
            }
            if(!canonical)continue;
            std::array<int,3> others={a,b,c};
            for(int t=0;t<3;++t) {
                const std::array<int,4> src={0,others[t],others[(t+1)%3],others[(t+2)%3]};
                Parity group(n), side(n);
                for(int d=0;d<n;++d) {
                    int pos[4];
                    for(int k=0;k<4;++k)pos[k]=(src[k]+d)%n;
                    // Both source pairs keep distinct side bits at the failure;
                    // the two source classes now all have one group bit.
                    if(d>best){
                        auto failure=group, secondary=side;
                        bool ok=true;
                        for(int k=1;k<4;++k)ok=ok && failure.put(pos[0],pos[k],0);
                        ok=ok && secondary.put(pos[0],pos[1],1) && secondary.put(pos[2],pos[3],1);
                        if(ok) {
                            best=d;
                            std::cout<<"witness "<<n<<" "<<d<<" sources";
                            for(auto x:src)std::cout<<" "<<x;
                            std::cout<<" colors";
                            // Each connected component can choose its root bit freely.
                            for(int x=0;x<n;++x)
                                std::cout<<" "<<2*failure.find(x).second+secondary.find(x).second;
                            std::cout<<std::endl;
                        }
                    }
                    if(!group.put(pos[0],pos[1],0)||!group.put(pos[0],pos[2],1)||
                       !group.put(pos[0],pos[3],1)||!side.put(pos[0],pos[1],1)||
                       !side.put(pos[2],pos[3],1))break;
                }
            }
        }
        std::cout<<"summary "<<n<<" "<<best<<std::endl;
    }
}
