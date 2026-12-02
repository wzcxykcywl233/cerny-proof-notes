// c++ -O3 -std=c++17 twelve_nested_pool_check.cpp -o check
// Run ./check j g for j=2 with g=2,3,4,5 and j=3 with g=2,3.
// Five-point minimal-family enumeration adapted from rank_five_inverse_check.cpp.
#include <algorithm>
#include <array>
#include <cstdio>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

using Row = std::array<int,5>;
using Table = std::array<int,32>;
std::vector<Row> perms;
std::vector<Table> pre;
std::vector<int> preserved;
std::map<Row,int> id;
std::set<std::vector<int>> seen;
std::vector<std::vector<int>> representatives;

Table preimage(const Row& row) {
    Table table{};
    for (int mask=0; mask<32; ++mask)
        for (int x=0; x<5; ++x)
            if (mask & (1<<row[x])) table[mask] |= 1<<x;
    return table;
}

// Zero common cuts means one orbit; exactly one common cut means two orbits.
void build(std::vector<int>& family, int first, int cuts, int target_cuts) {
    const int cut_count = __builtin_popcount(static_cast<unsigned>(cuts));
    if (cut_count < target_cuts) return;
    if (cut_count == target_cuts) {
        for (int omit : family) {
            int remainder = 32767;
            for (int g : family) if (g!=omit) remainder &= preserved[g];
            if (__builtin_popcount(static_cast<unsigned>(remainder)) == target_cuts) return;
        }
        if (seen.count(family)) return;
        representatives.push_back(family);
        for (const Row& p : perms) {
            std::vector<int> conj;
            for (int g : family) {
                Row q{};
                for (int x=0; x<5; ++x) q[p[x]]=p[perms[g][x]];
                conj.push_back(id.at(q));
            }
            std::sort(conj.begin(),conj.end());
            seen.insert(conj);
        }
        return;
    }
    for (int g=first; g<120; ++g) {
        int remaining = cuts & preserved[g];
        if (remaining==cuts) continue;
        family.push_back(g);
        build(family,g+1,remaining,target_cuts);
        family.pop_back();
    }
}

Table image(const Row&r){
 Table a{};for(int i=1;i<32;i++)a[i]=a[i&(i-1)] | 1<<r[__builtin_ctz((unsigned)i)];return a;
}
int cv(int mask){return __builtin_popcount((unsigned)mask);}
#include <queue>
#include <numeric>
using SmallRow=std::array<int,5>;
struct Move { SmallRow a; Table im;int c;};
using Moves=std::vector<Move>;
int BUD=121,START=4,SIZE=12,TAIL=59;
int finishRank(int k,int b,int tail){
 if(k==1)return b;if(k==2)return b+tail;if(k==3)return 2*b+SIZE-2+tail;if(k==4)return 4*b+3*SIZE-8+tail;return 9999;
}
Table before(const Moves& menu){
 Table d{};d.fill(999);d[31]=START;
 for(int pass=0;pass<31;pass++){bool done=true;for(int i=1;i<32;i++)if(d[i]<999)for(const auto& a:menu){
  int y=a.im[i],v=d[i]+a.c;if(v<d[y])d[y]=v,done=false;
 }if(done)break;}
 return d;
}
bool quick(const Table& d,int tail){for(int i=1;i<32;i++)if(finishRank(cv(i),d[i],tail)<=BUD)return true;return false;}
bool throughFour(const Moves& m,const Table& d,int tail){
 using Quad=std::array<int,4>;using Action=std::array<int,16>;
 auto am=[](Quad q){Action a{};for(int s=1;s<16;s++)a[s]=a[s&(s-1)] | (1<<q[__builtin_ctz((unsigned)s)]);return a;};
 auto enc=[](Quad x){return x[0]+5*x[1]+25*x[2]+125*x[3];};
 for(int E=1;E<32;E++)if(cv(E)==4 && d[E]<BUD){
  Quad labels{};int k=0;for(int i=0;i<5;i++)if(E>>i&1)labels[k++]=i;
  int prices[625];std::fill(prices,prices+625,999);std::queue<Quad> queue;
  queue.push(labels);prices[enc(labels)]=0;
  while(!queue.empty()){Quad x=queue.front();queue.pop();int c=prices[enc(x)];for(const auto& g:m){
    Quad y=x;int mask=0;for(int&j:y){j=g.a[j];mask|=1<<j;}
    if(cv(mask)!=4)continue;int i=enc(y);
    if(prices[i]>c+g.c){prices[i]=c+g.c;queue.push(y);}
  }}
  std::vector<std::pair<Action,int>> perms;Quad p{0,1,2,3};do{
   Quad y{};for(int i=0;i<4;i++)y[i]=labels[p[i]];
   int c=prices[enc(y)];if(c>0 && c<999)perms.push_back({am(p),c});
  }while(std::next_permutation(p.begin(),p.end()));
  bool all=true;
  for(int i=0;i<256;i++){int v=i;for(int&j:p){j=v%4;v/=4;}auto h=am(p);if(h[15]==15)continue;
   int z[16];std::fill(z,z+16,999);z[15]=d[E];
   for(int it=0;it<15;it++){bool done=true;for(int q=1;q<16;q++)if(z[q]<999){int y=h[q];
      if(z[y]>z[q]+d[E]+SIZE-3){z[y]=z[q]+d[E]+SIZE-3;done=false;}
      for(auto&[a,c]:perms){y=a[q];if(z[y]>z[q]+c){z[y]=z[q]+c;done=false;}}
   }if(done)break;}
   bool ok=false;for(int s=1;s<15;s++)if(finishRank(cv(s),z[s],tail)<=BUD)ok=true;
   if(!ok){all=false;break;}
  }
  if(all)return true;
 }
 return false;
}


std::vector<Move> rows;
std::vector<int> groups;std::vector<SmallRow> weights;
int exc(int mask,const SmallRow& sz){int e=0;for(int i=0;i<5;i++)if(mask>>i&1)e+=sz[i]-1;return e;}
int outgoing(const Move& g,int s){int a=0;for(int i=0;i<5;i++)if((s>>i&1) && !(s>>g.a[i]&1))++a;return a;}
bool allCheap(const Move&r,const SmallRow& w,int j){
 for(int g:groups){int v=outgoing(r,g);if(v && (j-1)*v>exc(g,w))return false;}return true;
}
long long trials=0,dead=0,late=0,initial=0;
std::set<SmallRow> exceptions;

int fitTail(const Moves& menu,const SmallRow& w,int j){
 if(j==3)return TAIL;  // This branch also transfers to t <= 3.
 int tail=TAIL,total=SIZE*(SIZE-1)/2,ker=0,largestSplit=0;
 for(int x:w){ker+=x*(x-1)/2;largestSplit=std::max(largestSplit,(x/2)*(x-x/2));}
 // Qw=Qfh; the kernel of f is obtained by splitting one fiber of w.
 if(START==4)tail=std::min(tail,total-(ker-largestSplit));
 int d[32];std::fill(d,d+32,999);for(int i=0;i<5;i++)d[1<<i]=0;
 for(int pass=0;pass<10;pass++){bool stable=true;
 for(int q=1;q<31;q++)if(cv(q)==2)for(auto&g:menu){
  int z=g.c+d[g.im[q]];if(d[q]>z){d[q]=z;stable=false;}
 }if(stable)break;}
 auto cut=[&](int t){int count=ker,hit=0;
 for(int i=0;i<5;i++)for(int k=0;k<i;k++)if(d[(1<<i)|(1<<k)]+START<=t){
    count+=w[i]*w[k];bool same=false;for(int o:groups)if((o>>i&1)&&(o>>k&1))same=true;
    if(!same)hit|=1<<i|1<<k;
 }
 if(t>=START+j-1)for(int g:groups)if(!(g&hit))count+=j-1;
 tail=std::min(tail,total-count+t);
 };
 cut(START+j-1);
 for(int s=1;s<31;s++)if(cv(s)==2 && d[s]<999)cut(START+d[s]);
 return tail;
}
bool fit(const Moves&m,const SmallRow& w,int j){auto d=before(m);if(quick(d,TAIL))return true;
 int tail=fitTail(m,w,j);return quick(d,tail)||throughFour(m,d,tail);}

using Post=std::array<Table,5>;
Post after(const Moves& menu){Post post;for(int k=1;k<=4;k++)for(int s=0;s<32;s++)post[k][s]=cv(s)<=k?0:999;
 for(int k=1;k<=4;k++)for(int pass=0;pass<31;pass++){bool stable=true;
  for(int q=1;q<32;q++)for(const Move&g:menu){int nv=post[k][g.im[q]]+g.c;if(post[k][q]>nv){post[k][q]=nv;stable=false;}}
  if(stable)break;
 }return post;
}
bool once(const Table&front,const Post&post,const Move&g,int tail){
 for(int i=1;i<32;i++)if(front[i]<BUD){int y=g.im[i];for(int k=1;k<=4;k++)
 if(finishRank(k,front[i]+g.c+post[k][y],tail)<=BUD)return true;}return false;
}
bool escape(Moves&m,const SmallRow& w,int j,int depth){
 if(depth>1 && escape(m,w,j,depth-1))return true;
 const auto fr=before(m);const auto po=after(m);const int to=fitTail(m,w,j);

 std::vector<int> opts;
 for(int a=1;a<31;a++){bool closed=true;for(const Move&g:m)if(g.im[a]&~a){closed=false;break;}if(closed)opts.push_back(a);}
 std::sort(opts.begin(),opts.end(),[&](int a,int b){return exc(a,w)<exc(b,w);});
 for(int a:opts){int e=exc(a,w);bool ok=true;
   // The radius bound is reduced according to the number of simultaneous exits.
   for(auto g:rows){if(!(g.im[a]&~a))continue; if(e+1<j && cv(g.im[31])<5)continue;
    if(e+1==j && !allCheap(g,w,j))continue;
    int L=e+1-(j-1)*(outgoing(g,a)-1);
    if(L<j)continue;
    if(L==j && !allCheap(g,w,j))continue;
    g.c=START+L;++trials;if(once(fr,po,g,to))continue;m.push_back(g);
    bool yes=fit(m,w,j);if(!yes && depth>1)yes=escape(m,w,j,depth-1);m.pop_back();
    if(!yes){ok=false;break;}
   }
   if(ok)return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=3){std::fprintf(stderr,"Usage: check middle-depth orbit-count\n");return 2;}
 const int j=std::atoi(argv[1]),ng=std::atoi(argv[2]);
 if(j<2||j>3||ng<2||ng>5||(j==3&&ng>3))return 2;
 const int depth=(j==2 && ng>=4)?3:2;
 Row a{0,1,2,3,4};do{id[a]=perms.size();perms.push_back(a);pre.push_back(preimage(a));int mask=0;
 for(int t=1;t<16;t++)if(pre.back()[t]==t)mask|=1<<(t-1);preserved.push_back(mask);}while(std::next_permutation(a.begin(),a.end()));
 std::vector<int> f;build(f,0,32767,(1<<(ng-1))-1);
 for(int i=0;i<3125;i++){int v=i;for(int&x:a){x=v%5;v/=5;}auto rr=image(a);if(cv(rr[31])>=4)rows.push_back({a,rr,0});}
 for(auto& fam:representatives){Moves m;for(int p:fam)m.push_back({perms[p],image(perms[p]),START+j-1});
 groups.clear();int seen=0;for(int i=0;i<5;i++)if(!(seen>>i&1)){int s=1<<i;for(int old=0;old!=s;){old=s;for(auto&g:m)s|=g.im[s];}groups.push_back(s);seen|=s;}
 weights.clear();SmallRow w{};auto gen=[&](auto&self,int i,int n)->void{if(i<5){for(int k=1;k<=n-4+i;k++){w[i]=k;self(self,i+1,n-k);}return;}if(n)return;for(int g:groups)if(exc(g,w)<j-1)return;weights.push_back(w);};gen(gen,0,SIZE);

 std::vector<Row> rel;
 for(const auto&p:perms){std::vector<int>ids;for(int k:fam){Row b{};for(int x=0;x<5;x++)b[p[x]]=p[perms[k][x]];ids.push_back(id.at(b));}
 std::sort(ids.begin(),ids.end());if(ids==fam)rel.push_back(p);}
 for(auto row:rows)if(cv(row.im[31])==4){row.c=START+j;bool minimal=true;std::vector<Row>stab;for(auto&p:rel){Row b{};for(int x=0;x<5;x++)b[p[x]]=p[row.a[x]];
 if(b<row.a){minimal=false;break;}if(b==row.a)stab.push_back(p);}if(!minimal)continue;m.push_back(row);
  if(quick(before(m),TAIL)||throughFour(m,before(m),TAIL)){m.pop_back();continue;}++initial;
  std::set<std::vector<int>> used;
  for(auto&w:weights){std::vector<int>ss;for(int a:groups)ss.push_back(exc(a,w));if(!allCheap(row,w,j))continue;std::vector<int> sw(w.begin(),w.end());if(used.count(sw))continue;
   for(const auto&p:stab){std::vector<int>w2(5);for(int i=0;i<5;i++)w2[p[i]]=w[i];used.insert(w2);}
   if(fit(m,w,j))continue;
   // Keep the full physical fiber distribution while selecting arbitrary unions.
   ++late;if(!escape(m,w,j,depth)){
      ++dead;
      if(j!=2||ng!=5||row.a!=SmallRow{0,0,2,3,4})throw std::runtime_error("unexpected residual map");
      exceptions.insert(w);
   }
  }
  m.pop_back();
 }
 }
 std::printf("middle %d orbits %d, classes %zu, residual rows %lld, fiber cases %lld, gate trials %lld, exceptions %lld\n",j,ng,representatives.size(),initial,late,trials,dead);
 if(j==2 && ng==5) {
   std::set<SmallRow> expected{{2,2,2,2,4},{2,2,2,3,3},{3,2,2,2,3}};
   if(exceptions!=expected || dead!=3)throw std::runtime_error("five-orbit residuals");
 } else if(dead)throw std::runtime_error("uncovered pool cases");
}
