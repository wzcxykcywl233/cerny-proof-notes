// Weighted distances on the two connected regular bipartite six-point graphs
// of degrees two and three, from the marked triple {0,1,2} to every orbit edge.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using namespace std;
using Perm = array<int,6>;
using Menu = vector<int>;
using Edges = vector<pair<int,int>>;
struct OrbitPartition {
    array<int,15> id;
    int points=6,edges;
    explicit OrbitPartition(int m) : edges(m) { iota(id.begin(),id.end(),0); }
    void join(int a,int b) {
        int p=id[a],q=id[b];
        if(p==q) return;
        for(auto& c:id) if(c==q) c=p;
        --(a<6 ? points : edges);
    }
};
struct Action { Perm p; array<int,9> e{}; };
struct Instance {
    vector<Action> group;
    unsigned target=0;
    int m=0;
    mutable vector<vector<int>> conjugates;
    vector<Menu> complete, cheap;
    explicit Instance(int mask) {
        Edges es;
        int idx=0;
        for(int i=0;i<6;++i) for(int j=i+1;j<6;++j,++idx) if(mask&(1<<idx)) {
            if(j<3) target|=1u<<es.size();
            es.emplace_back(i,j);
        }
        m=es.size();
        Perm p{0,1,2,3,4,5};
        do {
            Action a{p}; bool good=true;
            for(int i=0;i<m;++i) {
                auto [x,y]=es[i];
                auto [s,t]=minmax(p[x],p[y]);
                auto it=find(es.begin(),es.end(),make_pair(s,t));
                if(it==es.end()) { good=false; break; }
                a.e[i]=it-es.begin();
            }
            if(good) group.push_back(a);
        } while(next_permutation(p.begin(),p.end()));
        for(const auto& h:group) {
            // Only conjugate by maps preserving the marked triple.
            if(h.p[0]>=3 || h.p[1]>=3 || h.p[2]>=3) continue;
            vector<int> col;
            for(const auto& g:group) {
                Perm v;
                for(int x=0;x<6;++x) v[h.p[x]]=h.p[g.p[x]];
                auto found=find_if(group.begin(),group.end(),[&](const Action& a){return a.p==v;});
                col.push_back(found-group.begin());
            }
            conjugates.push_back(col);
        }
    }
    OrbitPartition add(OrbitPartition part,int i,bool full) const {
        for(int x=0;x<6;++x) part.join(x,group[i].p[x]);
        if(full) for(int x=0;x<m;++x) part.join(6+x,6+group[i].e[x]);
        return part;
    }
    bool valid(const OrbitPartition& p,bool full) const {
        return full ? p.points==1 && p.edges==1 : p.points<=2;
    }
    void generate(const OrbitPartition& part, Menu& stack,int start,bool full) {
        if(valid(part,full)) {
            for(int skipped:stack) {
                OrbitPartition smaller(m);
                for(int g:stack) if(g!=skipped) smaller=add(smaller,g,full);
                if(valid(smaller,full)) return;
            }
            if(full) {
                for(const auto& col:conjugates) {
                    Menu other;
                    for(int g:stack) other.push_back(col[g]);
                    sort(other.begin(),other.end());
                    if(other<stack) return;
                }
            }
            (full?complete:cheap).push_back(stack);
            return;
        }
        for(int i=start;i<(int)group.size();++i) {
            OrbitPartition next=add(part,i,full);
            if(next.points+next.edges==part.points+part.edges) continue;
            stack.push_back(i);
            generate(next,stack,i+1,full);
            stack.pop_back();
        }
    }
    int distance(const Menu& a,const Menu& b,int P,int C) const {
        array<int,9> dist{};
        fill(dist.begin(),dist.end(),1000);
        for(int i=0;i<m;++i) if(target&(1u<<i)) dist[i]=0;
        unsigned used=0;
        for(int count=0;count<m;++count) {
            int best=-1;
            for(int j=0;j<m;++j) if(!(used&(1u<<j)) && (best<0||dist[j]<dist[best])) best=j;
            used|=1u<<best;
            for(int g:a) {
                int u=group[g].e[best];
                dist[u]=min(dist[u],dist[best]+P);
            }
            for(int g:b) {
                int u=group[g].e[best];
                dist[u]=min(dist[u],dist[best]+C);
            }
        }
        return *max_element(dist.begin(),dist.begin()+m);
    }
    void check(int mask) {
        Menu stack;
        generate(OrbitPartition(m),stack,0,true);
        generate(OrbitPartition(m),stack,0,false);
        cerr<<mask<<" full="<<complete.size()<<" cheap="<<cheap.size()<<endl;
        int w5=0,w6=0;
        for(const Menu& a:complete) for(const Menu& b:cheap) {
            w5=max(w5,distance(a,b,6,5)); w6=max(w6,distance(a,b,7,3));
        }
        cout<<mask<<" "<<complete.size()<<" "<<cheap.size()<<" "<<w5<<" "<<w6<<endl;
    }
};
int main() {
    for(int mask:{4920,12466,13242}) {
        Instance it(mask);
        it.check(mask);
    }
}
