// Compile with c++ -O3 -std=c++17 two_orbits_depth_three_check.cpp.
// Minimal two-orbit families as in the section-48 six-state group checker.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <vector>
#include <stdexcept>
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

// Four-point local certificates for the physical four-point images.
using FourMap=array<int,16>;
FourMap fourMap(const array<int,4>& x){FourMap r{};for(int i=1;i<16;i++)r[i]=r[i&(i-1)]|1<<x[__builtin_ctz((unsigned)i)];return r;}
int localFour(const vector<pair<FourMap,int>>&perms,FourMap r,int F,int start,int tail,int n){
 int d[16];fill(d,d+16,999);d[15]=0;
 for(int run=0;run<15;run++){bool change=false;for(int i=1;i<16;i++)if(d[i]<999){
   if(d[r[i]]>d[i]+F){d[r[i]]=d[i]+F;change=true;}
   for(auto& [p,price]:perms)if(d[p[i]]>d[i]+price){d[p[i]]=d[i]+price;change=true;}
 }if(!change)break;}
 int best=999;for(int i=1;i<16;i++){int t=start+d[i];
 if(pop(i)==1)best=min(best,t);if(pop(i)==2)best=min(best,t+tail);
 if(pop(i)==3)best=min(best,2*t+n-2+tail);
 }return best;
}
int fourSuffix(const Fam& group,const Singular& h,int n,int tail){
 int d[64];fill(d,d+64,999);d[63]=1;
 for(int pass=0;pass<63;pass++){bool change=false;for(int i=1;i<64;i++)if(d[i]<999){
   int y=h.image[i];if(d[y]>d[i]+4){d[y]=d[i]+4;change=true;}
   for(int a:group){y=act[a][i];if(d[y]>d[i]+3){d[y]=d[i]+3;change=true;}}
 }if(!change)break;}
 int all=999;
 for(int E=1;E<64;E++)if(d[E]<99 && pop(E)==4){
   int ds[1296];std::fill(ds,ds+1296,999);array<int,4> seq{};int q=0;
   for(int i=0;i<6;i++)if(E>>i&1)seq[q++]=i;
   auto encode=[](array<int,4>s){return s[0]+6*s[1]+36*s[2]+216*s[3];};ds[encode(seq)]=0;
   vector<pair<Perm,int>> g6{{h.row,4}};for(int a:group)g6.push_back({::perms[a],3});
   vector<int> active{encode(seq)};for(;;){bool changed=false;
    for(int i:vector<int>(active)){array<int,4>a{};int t=i;for(int&x:a){x=t%6;t/=6;}
      for(auto&[p,c]:g6){auto b=a;for(int&x:b)x=p[x];int j=encode(b);
        if(ds[j]>ds[i]+c){if(ds[j]>=999)active.push_back(j);changed=true;ds[j]=ds[i]+c;}
      }
    }if(!changed)break;
   }
   vector<pair<FourMap,int>> perms4;
   array<int,4> p4{0,1,2,3};do{array<int,4>a{};for(int i=0;i<4;i++)a[i]=seq[p4[i]];
    int cost=ds[encode(a)];if(cost>0 && cost<999)perms4.push_back({fourMap(p4),cost});
   }while(next_permutation(p4.begin(),p4.end()));
   int worst=0;
   for(int k=0;k<256;k++){int num=k;for(int &x:p4){x=num%4;num/=4;}auto r=fourMap(p4);
    if(r[15]==15)continue;worst=max(worst,localFour(perms4,r,d[E]+n-3,d[E],tail,n));
   }
   all=min(all,worst);
 }
 return all;
}

void verify(int n, const vector<Fam>& groups, const vector<Singular>& singular) {
    const int target=(n-1)*(n-1);
    const int pair=(n==13?69:59);
    int direct=0, lifted=0, quotient=0, directMax=0, liftedMax=0;
    for(const auto& group:groups) {
        int large=1;
        for(int old=0;old!=large;) {
            old=large;
            for(int a:group)large|=act[a][large];
        }
        if(pop(large)<3)large=63^large;
        const int small=63^large;
        for(const auto& h:singular) {
            int out=0,in=0;
            for(int i=0;i<6;++i) {
                const bool before=large&(1<<i), after=large&(1<<h.row[i]);
                out+=before&&!after;
                in+=!before&&after;
            }
            if(!out || !in || out+in>3) continue;
            int bound=originalPrice(group,h.image,n,4,3,pair);
            if(bound<=target) {
                ++direct;
                directMax=max(directMax,bound);
                continue;
            }
            // Both points in the small orbit leave and have the same image.
            // Each of the four outer points survives in the five-point image.
            if(pop(small)==2 && in==2 && out==1 && pop(h.image[small])==1 &&
               !(h.image[small]&small) && (h.image[63]&large)==large) {
                ++quotient;
                continue;
            }
            if(pop(small)!=2 || in!=1 || out!=2)
                throw runtime_error("unexpected crossing in four-image case");
            ++lifted;
            liftedMax=max(liftedMax,fourSuffix(group,h,n,pair-2));
        }
    }
    cout<<"n "<<n<<" direct "<<direct<<" maximum "<<directMax
        <<", four-image "<<lifted<<" maximum "<<liftedMax
        <<", five-quotient "<<quotient<<endl;
    if(direct+lifted+quotient!=810936 || quotient!=8832 || lifted!=(n==13?576:1152)
       || liftedMax>target || directMax>target)throw runtime_error("original price bound");
}
int main() {
    auto groups=families(2);
    vector<Singular> singular;
    for(int r=0;r<46656;r++) {
        int enc=r;Perm p{};
        for(int&x:p){x=enc%6;enc/=6;}
        auto im=images(p);
        if(pop(im[63])==5)singular.push_back({p,im});
    }
    verify(12,groups,singular);
    verify(13,groups,singular);
}
