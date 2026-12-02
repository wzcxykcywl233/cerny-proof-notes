// c++ -std=c++17 -O2 fixed_row_selector_check.cpp -o /tmp/fixed-row
// /tmp/fixed-row 4 trace    (list each actual segment start and its raw word)
// /tmp/fixed-row 8          (independent raw reverse pair BFS through q=8)
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
using namespace std;

struct Table {
    int q, m, n, rows, base, count, L;
    vector<vector<int>> f;
    // H+, H-, select, wide first/back/next/self, selected first/back/next/self.
    Table(int q0) : q(q0), m(q*q), n(2*m), rows(2*q), base(n*rows),
                    count(base+rows*(q-1)), L(m/2-1), f(11,vector<int>(count)) {
        for (int z=0; z<count; ++z) {
            int y = z<base ? z/n : (z-base)/(q-1);
            int x = z<base ? z%n : 0;
            int counter = z<base ? 0 : (z-base)%(q-1)+1;
            for (int a=0; a<11; ++a) {
                if (a<=1) f[a][z]=y*n+mod(x+(a==0?1:-1));
                else if (a==2) {
                    int next=(counter+1)%q;
                    f[a][z]=(x==0 && next>0) ? base+y*(q-1)+next-1 : y*n+x;
                } else {
                    int type=(a-3)%4, target=y;
                    int nextx=x;
                    if (x==0 && (a<7 || counter==y/2) && ((type==0)==(y%2==0))) {
                        target=endrow(y,type);
                        nextx=jump(y,type);
                    }
                    f[a][z]=target*n+nextx;
                }
            }
        }
    }
    int mod(int v) const { return (v%n+n)%n; }
    int shift(int y) const { return y%2 ? (y/2-q/2)*(q/2) : 0; }
    int endrow(int y,int type) const {
        if (type==0 || type==2) return (y+1)%rows;
        return type==1?y-1:y;
    }
    int jump(int y,int type) const {
        int weight=type==1 && y%4==1 ? 5:1;
        return mod(weight*L+shift(endrow(y,type))-shift(y));
    }
    vector<int> pairdist() const {
        vector<vector<vector<int>>> inv(11,vector<vector<int>>(count));
        for(int a=0;a<11;++a) for(int i=0;i<count;++i) inv[a][f[a][i]].push_back(i);
        vector<int> dist(count*count,-1), todo;
        auto add=[&](int x,int y,int d){
            if(x>y) swap(x,y);
            int id=x*count+y;
            if(dist[id]<0) { dist[id]=d; todo.push_back(id); }
        };
        for(int i=0;i<count;++i) add(i,i,0);
        for(size_t k=0;k<todo.size();++k) {
            int id=todo[k], x=id/count,y=id%count;
            for(int a=0;a<11;++a)
                for(int p:inv[a][x]) for(int z:inv[a][y]) add(p,z,dist[id]+1);
        }
        assert(todo.size()==size_t(count)*(count+1)/2);
        return dist;
    }
};

struct Replay {
    const Table& t;
    bool trace;
    vector<int> S,dist,stamp,start,segment;
    int depth=0,total=0,shortest=1,ratio_n=0,ratio_d=1,cursor=0;
    Replay(const Table& t0,bool exact,bool trace0):t(t0),trace(trace0),S(t.count),
        dist(exact?t.pairdist():vector<int>{}),stamp(t.count,0) {
        iota(S.begin(),S.end(),0); snapshot();
    }
    void snapshot() {
        if(trace) start=S;
        if(dist.empty() || S.size()<2) return;
        shortest=t.count*t.count;
        for(size_t j=1;j<S.size();++j) {
            for(size_t i=0;i<j;++i) {
                int x=S[i], y=S[j];
                if(x>y) swap(x,y);
                shortest=min(shortest,dist[x*t.count+y]);
                if(shortest==1) return;
            }
        }
    }
    void letter(int a,int expected_loss=0,int proven_cap=0) {
        ++total; ++depth;
        if(trace) segment.push_back(a);
        vector<int> out;
        for(int x:S) {
            int y=t.f[a][x];
            if(stamp[y]!=total) { out.push_back(y); stamp[y]=total; }
        }
        assert(S.size()-out.size()==size_t(expected_loss));
        S.swap(out);
        if(!expected_loss) return;
        assert(depth<=proven_cap);
        if(!dist.empty()) {
            assert(depth<=15*shortest);
            if(depth*ratio_d>ratio_n*shortest) { ratio_n=depth; ratio_d=shortest; }
        }
        if(trace) {
            cout<<"start"; for(int x:start) cout<<" "<<x;
            cout<<" | word"; for(int x:segment) cout<<" "<<x;
            cout<<" | length "<<depth<<" | c ";
            if(!dist.empty()) cout<<shortest; else cout<<"unchecked";
            cout<<"\n"; segment.clear();
        }
        depth=0; snapshot();
    }
    void turn(int destination,bool forward=false) {
        int delta=t.mod(destination-cursor);
        if(!forward && delta>t.m) delta-=t.n;
        for(int k=0;k<abs(delta);++k) letter(delta>0?1:0);
        cursor=destination;
    }
    void first(int j) { for(int i=0;i<j;++i) letter(2); letter(7); }
    void run() {
        int m=t.m,q=t.q,L=t.L;
        letter(1,t.count-t.base,1); cursor=1;
        for(auto pass:array<array<int,2>,3>{{{1,0},{0,3},{1,1}}}) {
            int x0=cursor+(pass[0]-(cursor%2)+2)%2;
            for(int i=0;i<m;++i) {
                turn(t.mod(x0+2*i),true); letter(3+pass[1],q,3);
            }
        }
        assert(int(S.size())==m*q);
        for(int batch=1;batch<m;++batch) {
            vector<pair<int,int>> sources;
            int startcol=cursor;
            for(int j=0;j<q;++j) {
                int step=j%2?1:3;
                int source=t.mod(2*(j+batch*step)*L);
                sources.push_back({t.mod(source-startcol),j});
            }
            sort(sources.begin(),sources.end());
            vector<int> mids;
            for(auto [dis,j]:sources) {
                int source=t.mod(startcol+dis);
                turn(source,true); first(j);
                mids.push_back(t.mod(source+t.jump(2*j,0)));
            }
            sort(mids.begin(),mids.end());
            vector<pair<int,int>> groups;
            for(int col:mids) {
                if(groups.empty() || groups.back().first!=col) groups.push_back({col,0});
                groups.back().second++;
            }
            if(q>=8) assert(int(groups.size())==q);
            int cut=0,gap=-1,sz=groups.size();
            for(int i=0;i<sz;++i) {
                int g=t.mod(groups[i].first-groups[(i+sz-1)%sz].first);
                if(g>gap) { cut=i;gap=g; }
            }
            for(int i=0;i<sz;++i) {
                auto [col,hits]=groups[(cut+i)%sz];
                int nextgap=t.mod(col-cursor);
                if(i>0) {
                    int nearest=m;
                    for(int k=i;k<sz;++k) {
                        int delta=t.mod(groups[(cut+k)%sz].first-cursor);
                        nearest=min({nearest,delta,t.n-delta});
                    }
                    assert(nextgap==nearest);
                    if(!dist.empty()) assert(shortest>=min(nearest+1,m/4+1));
                } else if(!dist.empty()) assert(shortest>=m/4+1);
                turn(col,i>0);
                letter(4,hits,i==0?3*m+q*(q+1)/2+1:nextgap+1);
            }
        }
        for(int j=0;j<q-1;++j) {
            int source=t.mod(2*j*L);
            turn(source); first(j);
            turn(t.mod(source+t.jump(2*j,0))); letter(5,1,2*m+q+1);
        }
        assert(S.size()==1 && depth==0);
        cout<<"q="<<q<<" states="<<t.count<<" length="<<total;
        if(!dist.empty()) {
            int g=gcd(ratio_n,ratio_d), hard=dist[m],h=(m+4)/5;
            assert(hard>=h+(h-1)*(m/4-1));
            cout<<" max-ratio="<<ratio_n/g<<"/"<<ratio_d/g<<" hard-pair="<<hard;
        }
        cout<<"\n";
    }
};

int main(int argc,char**argv) {
    int q=argc>1?stoi(argv[1]):4;
    if(q!=4&&q!=8&&q!=16) return 2;
    Table t(q); Replay(t,q<=8,argc>2&&string(argv[2])=="trace").run();
}
