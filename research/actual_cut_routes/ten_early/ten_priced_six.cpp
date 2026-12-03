#include <algorithm>
#include <array>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using R=array<int,6>;using T=array<int,64>;using R5=array<int,5>;
int pc(int a){return __builtin_popcount((unsigned)a);}
int first(int a){return __builtin_ctz((unsigned)a);}
struct G{R f;T im;int p;G(const R& r,int c):f(r),p(c){im[0]=0;for(int s=1;s<64;s++)im[s]=im[s&(s-1)]|1<<f[first(s)];}};using M=vector<G>;
int finish(int k,int b,int D){if(k==1)return b;if(k==2)return b+D;if(k==3)return 2*b+8+D;if(k==4)return b<=5?81:4*b+22+D;return 999;}
T before(const M& m){T t;t.fill(999);t[63]=1;
 for(int lap=0;lap<63;lap++){bool ok=true;for(int s=1;s<=63;s++)if(t[s]<81)for(const auto& a:m){int v=a.im[s];if(t[v]>t[s]+a.p)t[v]=t[s]+a.p,ok=false;}if(ok)break;}return t;}
bool works(const T&t,int D){for(int s=1;s<=63;s++)if(finish(pc(s),t[s],D)<=81)return true;return false;}
T pairPrices(const M&m){T t;t.fill(999);for(int i=0;i<6;i++)t[1<<i]=0;
 for(int lap=0;lap<15;lap++){bool ok=true;for(int s=1;s<63;s++)if(pc(s)==2)for(const auto&a:m)if(t[s]>t[a.im[s]]+a.p)t[s]=t[a.im[s]]+a.p,ok=false;if(ok)break;}return t;}
int tail(const R& wt,const T&p){int k=0;for(int i:wt)k+=i*(i-1)/2;
 int opt=46-k;for(int s=1;s<63;s++)if(pc(s)==2 && p[s]<999){int pairs=k;for(int i=0;i<6;i++)for(int l=0;l<i;l++)if(p[(1<<i)|(1<<l)]<=p[s])pairs+=wt[i]*wt[l];opt=min(opt,46+p[s]-pairs);}return opt;}
bool pin(const M& m,const T& front,int D){
 for(int E=1;E<63;E++)if(pc(E)==4 && front[E]<48){int lbl[4],k=0;for(int i=0;i<6;i++)if(E>>i&1)lbl[k++]=i;int mask[16]{};for(int s=1;s<16;s++)mask[s]=mask[s&(s-1)]|1<<lbl[first(s)];
   bool all=true;for(int code=0;code<256;code++){int id=code,pt[4];for(int&i:pt)i=lbl[id%4],id/=4;int im[16]{};for(int s=1;s<16;s++)im[s]=im[s&(s-1)]|1<<pt[first(s)];
     if(pc(im[15])==4 || finish(pc(im[15]),2*front[E]+7,D)<=81)continue;
     auto dd=front;bool ok=false;for(int lap=0;lap<64;lap++){bool change=false;for(int s=1;s<16;s++)if(dd[im[s]]>dd[mask[s]]+front[E]+7)dd[im[s]]=dd[mask[s]]+front[E]+7,change=true;
      for(int s=1;s<=63;s++)if(dd[s]<81)for(const auto&a:m)if(dd[a.im[s]]>dd[s]+a.p)dd[a.im[s]]=dd[s]+a.p,change=true;
      if(works(dd,D)){ok=true;break;}if(!change)break;
     }if(!ok){all=false;break;}
   }if(all)return true;
 }return false;
}
R5 digits(string v){R5 r;for(int i=0;i<5;i++)r[i]=v[i]-'0';return r;}
struct Case{vector<int> fam;R5 c,w;};
vector<R5> perm5;
long long checked=0,direct=0,paired=0,pinned=0,fail=0;
void run(const Case& data,int depth,int j,ostream& out){
 int t=depth+2,hc=depth+1;int dup=0,count[5]{};for(int k:data.c)count[k]++;for(int i=0;i<5;i++)if(count[i]==2)dup=i;
 auto familyOkay=[&](const R5&p){if(j==1)return p==(data.fam.empty()?perm5[0]:perm5[data.fam[0]]);for(int i=0;i<5;i++){int z=1<<i;for(int a=0;a<5;a++)for(int g:data.fam)for(int u=0;u<5;u++)if(z>>u&1)z|=1<<perm5[g][u];if(!(z>>p[i]&1))return false;}return true;};
 for(const auto&b:perm5)for(int y=0;y<5;y++){int o=b[y];if(data.w[o]<2)continue;R5 bi;R h;for(int i=0;i<5;i++)bi[b[i]]=i,h[i]=b[i];h[5]=b[y];
  vector<R> Fs;
  if(depth==0){R5 ww;for(int i=0;i<5;i++)ww[i]=b[b[i]];if(!familyOkay(ww))continue;Fs.push_back(h);}
  else for(auto&W:perm5)if(familyOkay(W))for(int sw=0;sw<2;sw++){R f;for(int i=0;i<5;i++){int q=bi[W[i]];f[i]=sw&&q==y?5:q;}f[5]=sw?y:5;Fs.push_back(f);}
  int amb=0;for(int i=0;i<5;i++)if(data.c[i]==o)amb|=1<<i;
  for(auto&F:Fs)for(int sub=amb;;sub=(sub-1)&amb){R q;for(int i=0;i<5;i++)q[i]=(sub>>i&1)?5:bi[data.c[i]];
   for(int last=0;last<6;last++){q[5]=last;M m{G(F,1),G(h,hc),G(q,j+1)};
    for(int g:data.fam){R p;for(int i=0;i<6;i++)p[i]=perm5[g][h[i]];m.emplace_back(p,hc+t+j-1);}
    ++checked;auto fr=before(m);if(works(fr,42)){++direct;continue;}auto pairs=pairPrices(m);
    for(int z=1;z<data.w[o];z++){R wt;for(int i=0;i<5;i++)wt[i]=data.w[b[i]];wt[y]=z;wt[5]=data.w[o]-z;
    int D=tail(wt,pairs);if(works(fr,D)){++paired;continue;}if(pin(m,fr,D)){++pinned;continue;}
    ++fail;for(int g:data.fam)out<<g<<",";out<<";";for(int a:data.c)out<<a;out<<";";for(int a:data.w)out<<a;out<<";";
    for(int a:F)out<<a;out<<";";for(int a:h)out<<a;out<<";";for(int a:q)out<<a;out<<";";for(int a:wt)out<<a;out<<"\n";
    }
   }if(!sub)break;
  }
 }
}
int runLift(int argc,char**argv){int d=atoi(argv[1]),j=atoi(argv[2]);R5 a{0,1,2,3,4};do{perm5.push_back(a);}while(next_permutation(a.begin(),a.end()));
 ifstream in(argv[3]);ofstream out(argv[4]);string line;int cases=0;
 while(getline(in,line)){size_t p=line.find("missing fam ");if(p==string::npos)continue;istringstream ss(line.substr(p+12));string token;Case c;while(ss>>token&&token!="h")c.fam.push_back(stoi(token));ss>>token;c.c=digits(token);ss>>token>>token;c.w=digits(token);run(c,d,j,out);cases++;}
 cout<<"cases "<<cases<<" checked "<<checked<<" direct "<<direct<<" paid "<<paired<<" pin "<<pinned<<" remaining "<<fail<<endl;return 0;}
vector<G> allRows;
struct Count{long long cases=0,ordinary=0,fail=0,trials=0;};
using Post=array<T,5>;
Post after(const M&m){Post p;for(int k=1;k<=4;k++)for(int s=1;s<=63;s++)p[k][s]=pc(s)<=k?0:999;
 for(int k=1;k<=4;k++)for(int t=0;t<64;t++){bool change=false;for(int s=1;s<=63;s++)for(auto&g:m){
 int y=p[k][g.im[s]]+g.p;if(y<p[k][s])p[k][s]=y,change=true;}if(!change)break;}return p;}
bool once(const T& front,const Post&post,const G&r,int D){
 for(int i=1;i<=63;i++)if(front[i]<81){for(int k=1;k<=4;k++)if(finish(k,front[i]+r.p+post[k][r.im[i]],D)<=81)return true;}return false;
}
bool shorterLift(const M& m,const R&wt,int D,int rounds){
 auto front=before(m);std::vector<int> order;for(int s=1;s<=63;s++)if(front[s]<81)order.push_back(s);
 std::sort(order.begin(),order.end(),[&](int a,int b){return front[a]<front[b];});
 std::array<R,64> mapping{};mapping[63]=R{0,1,2,3,4,5};
 for(int s:order)for(auto&r:m){int z=r.im[s];if(front[z]==front[s]+r.p)for(int x=0;x<6;x++)mapping[z][x]=r.f[mapping[s][x]];}
 for(int E:order){int k=pc(E);if(k<3||k>4)continue;bool all=true;
   int targets=k==3?216:1296;
   for(int enc=0;enc<targets;enc++){int code=enc,z=0;R q{};for(int i=0;i<6;i++)if(E>>i&1){q[i]=code%6;code/=6;z|=1<<mapping[E][q[i]];}
    if(pc(z)==k)continue;G a(q,12-k);for(int U=1;U<=63;U++)if(U&~E)a.im[U]=U;
    M allrows=m;allrows.push_back(a);auto prices=before(allrows);
    if(works(prices,D))continue;int dd=std::min(D,tail(wt,pairPrices(allrows)));
    if(works(prices,dd)||pin(allrows,prices,dd))continue;
    if(rounds>1&&shorterLift(allrows,wt,dd,rounds-1))continue;
    all=false;break;
   }
   if(all)return true;
 }return false;
}
bool solve(M& m,const R&wt,int depth,Count& stats){
 auto fr=before(m);auto pp=pairPrices(m);int D=tail(wt,pp);if(works(fr,D)||pin(m,fr,D)||shorterLift(m,wt,D,1))return true;
 auto po=after(m);struct Search{int cost,pool,target;};vector<Search> options;
 for(int A=1;A<63;A++){bool closed=true;for(auto&g:m)if(g.im[A]&~A){closed=false;break;}if(!closed)continue;
   int e=0;for(int i=0;i<6;i++)if(A>>i&1)e+=wt[i]-1;options.push_back({2+e,A,63^A});}
 sort(options.begin(),options.end(),[](Search a,Search b){if(a.cost!=b.cost)return a.cost<b.cost;return pc(a.pool)>pc(b.pool);});
 for(auto [cost,A,B]:options){bool all=true;for(const auto& r:allRows){if(!(r.im[A]&B))continue;int k=pc(r.im[63]);if(finish(k,1+cost,D)<=81)continue;++stats.trials;
   auto x=r;x.p=cost;if(once(fr,po,x,D))continue;m.push_back(x);
   auto ff=before(m);bool good=works(ff,D);if(!good){int better=tail(wt,pairPrices(m));good=works(ff,better)||pin(m,ff,better)||shorterLift(m,wt,better,1);}
   if(!good && depth>1)good=solve(m,wt,depth-1,stats);m.pop_back();if(!good){all=false;break;}
 }if(all)return true;}return false;
}
void peel(M& m,const R& F,const R& g,const R&wt,int price){
 R q{};int core=0;
 for(int i=0;i<6;i++)if(wt[g[i]]==1)for(int s=0;s<6;s++)if(F[s]==g[i]){q[i]=s;core|=1<<i;break;}
 if(!core)return;G row(q,price);for(int mask=1;mask<64;mask++)if(mask&~core)row.im[mask]=mask;
 m.push_back(row);
}
int runGates(int argc,char**argv){int d0=atoi(argv[1]),j=atoi(argv[2]),depth=atoi(argv[3]);ifstream in(argv[4]);ofstream out(argv[5]);string line;
 vector<R5> per;R5 t{0,1,2,3,4};do{per.push_back(t);}while(next_permutation(t.begin(),t.end()));
 for(int i=0;i<46656;i++){int v=i;R a;for(int& x:a)x=v%6,v/=6;G g(a,1);if(pc(g.im[63])>=4)allRows.push_back(g);}
 Count x;while(getline(in,line)){istringstream ss(line);vector<string> f;string a;while(getline(ss,a,';'))f.push_back(a);R F,h,q,w;
 for(int i=0;i<6;i++)F[i]=f[3][i]-'0',h[i]=f[4][i]-'0',q[i]=f[5][i]-'0',w[i]=f[6][i]-'0';
 M m{G(F,1),G(h,d0+1),G(q,j+1)};istringstream fam(f[0]);while(getline(fam,a,','))if(!a.empty()){int idx=stoi(a);R r;for(int i=0;i<6;i++)r[i]=per[idx][h[i]];m.emplace_back(r,2*d0+j+2);}
 if(d0==1)peel(m,F,h,w,1);peel(m,F,q,w,j);
 ++x.cases;if(depth==0){auto fr=before(m);int dt=tail(w,pairPrices(m));if(!works(fr,dt)&&!pin(m,fr,dt)&&!shorterLift(m,w,dt,1)){++x.fail;out<<line<<"\n";}continue;}if(!solve(m,w,depth,x)){++x.fail;out<<line<<"\n";}if(x.cases%1000==0)cerr<<x.cases<<" cases "<<x.trials<<" gates "<<x.fail<<" unresolved"<<endl;
 }cout<<x.cases<<" tested "<<x.trials<<" trials "<<x.fail<<" fail"<<endl;return 0;}

int main(int argc,char**argv){
  if(finish(3,1+(1+4+1),42)>81)throw std::runtime_error("uncovered low-rank six-point exit");
  if(argc==6 && std::string(argv[1])=="lift")return runLift(argc-1,argv+1);
  if(argc==7 && std::string(argv[1])=="gate")return runGates(argc-1,argv+1);
  throw std::runtime_error("use lift j input residual or gate j depth input residual");
}
