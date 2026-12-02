// Rank-six entry. Compile with c++ -O3 -std=c++17 rank_six_one_crossing.cpp.
// Minimal two-orbit families as in the section-48 six-state group checker.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <vector>
#include <fstream>
using namespace std;
using Perm=array<int,6>;
using Fam=vector<int>;
vector<Perm> perms;
int conj[720][720],best[720],act[720][64]; vector<int> achieve[720];
int pop(int s){return __builtin_popcount((unsigned)s);}
int components(const Fam& f,int omit=-1){
 int v[6]={0,1,2,3,4,5};
 for(int a:f)if(a!=omit)for(int i=0;i<6;i++){
  int x=v[i], y=v[perms[a][i]];if(x!=y)for(int& c:v)if(c==y)c=x;
 }
 int m=0;for(int x:v)m|=1<<x;return pop(m);
}
Fam canonical(const Fam& f){
 int b=720;for(int a:f)b=min(b,best[a]);
 Fam out=f,t(f.size());sort(out.begin(),out.end());
 for(int a:f)if(best[a]==b)for(int g:achieve[a]){
   for(int i=0;i<int(f.size());i++)t[i]=conj[g][f[i]];
   sort(t.begin(),t.end());if(t<out)out=t;
 }
 return out;
}
vector<Fam> families(int target) {
 if(perms.empty()){
 Perm a={0,1,2,3,4,5}; do{perms.push_back(a);}while(next_permutation(a.begin(),a.end()));
 for(int x=0;x<720;x++){
  for(int s=1;s<64;s++)act[x][s]=act[x][s&(s-1)]|1<<perms[x][__builtin_ctz(s)];
  best[x]=720;
  for(int g=0;g<720;g++){
   Perm t;for(int i=0;i<6;i++)t[perms[g][i]]=perms[g][perms[x][i]];
   int id=lower_bound(perms.begin(),perms.end(),t)-perms.begin();
   conj[g][x]=id;best[x]=min(best[x],id);
  }
  for(int g=0;g<720;g++)if(conj[g][x]==best[x])achieve[x].push_back(g);
 }
 }
 set<Fam> open={{}};vector<Fam> completed;
 for(int k=1;k<=6-target;k++){
  set<Fam> next,done;
  for(const Fam& f:open){
   int c=components(f);
   for(int a=1;a<720;a++){
    Fam h=f;h.push_back(a);int nc=components(h);if(nc>=c||nc<target)continue;
    bool minimal=true;for(int b:f)if(components(h,b)==nc){minimal=false;break;}
    if(!minimal)continue;
    auto z=canonical(h);
    if(nc==target)done.insert(z);else next.insert(z);
   }
  }
  cerr<<"size "<<k<<" partial "<<next.size()<<" done "<<done.size()<<"\n";
  completed.insert(completed.end(),done.begin(),done.end());open=std::move(next);
 }return completed;
}

constexpr int INF=100000;
using Image = array<int,64>;
struct Singular { Perm row; Image image; };

Image images(const Perm& row) {
    Image action{};
    for (int s=1; s<64; ++s)
        action[s]=action[s&(s-1)] | (1<<row[__builtin_ctz(s)]);
    return action;
}

// Pay one original f to enter all six representatives. At ranks 4, 3 and
// 2 one may instead finish with two, one or zero physical Pin sandwiches
// and the supplied physical pair bound.
int originalPrice(const Fam& g, const Image& singular,int n,int gate,int cheap,int pair) {
    int distance[64];
    fill(distance,distance+64,INF);
    distance[63]=0;
    bool used[64]{};
    int result=INF;
    for (;;) {
        int state=0;
        for (int s=1; s<64; ++s)
            if (!used[s] && distance[s]<distance[state]) state=s;
        if (!state || distance[state]+1>=result) return result;
        used[state]=true;
        int t=distance[state]+1;
        switch (pop(state)) {
            case 1: result=min(result,t); break;
            case 2: result=min(result,t+pair); break;
            case 3: result=min(result,2*t+n-2+pair); break;
            case 4: result=min(result,4*t+3*n-8+pair); break;
        }
        for (int a:g) {
            int next=act[a][state];
            distance[next]=min(distance[next],distance[state]+cheap);
        }
        int next=singular[state];
        distance[next]=min(distance[next],distance[state]+gate);
    }
}

bool checkCrossing(const vector<Fam>& groups,int n,int gate,int cheap,int pair,int expected,bool both=false) {
    vector<Singular> rows;
    for (int code=0; code<46656; ++code) {
        int v=code;
        Perm row{};
        for (int& x:row) {x=v%6; v/=6;}
        auto im=images(row);
        if (pop(im[63])==5) rows.push_back({row,im});
    }
    long long count=0;
    int worst=0;
    for (const auto& group:groups) {
        int large=1;
        for (;;) {
            int next=large;
            for (int g:group) next|=act[g][large];
            if (large==next) break;
            large=next;
        }
        if (pop(large)<3) large=63^large;
        // For a 3+3 split, either orbit may be chosen as source. Use the
        // one containing the first representative in this labeling.
        for (const auto& h:rows) {
            int outgoing=0, incoming=0;
            for (int x=0; x<6; ++x) {
                bool before=large&(1<<x), after=large&(1<<h.row[x]);
                if (before&&!after) ++outgoing;
                if (after&&!before) ++incoming;
            }
            if (outgoing==1 && incoming<=1 && (!both || incoming==1)) {
                ++count;
                worst=max(worst,originalPrice(group,h.image,n,gate,cheap,pair));
            }
        }
    }
    cout<<"n "<<n<<", cheap "<<cheap<<", singular "<<gate<<", pair "<<pair<<", two-orbit groups "<<groups.size()<<", rank-five crossing rows "<<count
        <<", largest original bound "<<worst<<"\n";
    return groups.size()==121 && count==(both?512808:585024) && worst==expected;
}

int main() {
    auto groups=families(2);
    bool eleven=checkCrossing(groups,11,4,3,49,87,true);
    bool twelve=checkCrossing(groups,12,5,2,58,112);
    bool thirteen=checkCrossing(groups,13,5,3,68,129);
    bool fourteen=checkCrossing(groups,14,5,4,79,147);
    return eleven && twelve && thirteen && fourteen ? 0 : 1;
}
