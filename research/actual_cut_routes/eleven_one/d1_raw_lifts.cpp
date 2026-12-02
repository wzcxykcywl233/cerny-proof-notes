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
int finish(int k,int b,int D){if(k==1)return b;if(k==2)return b+D;if(k==3)return 2*b+9+D;if(k==4)return 4*b+25+D;return 999;}
T before(const M& m){T t;t.fill(999);t[63]=1;
 for(int lap=0;lap<63;lap++){bool ok=true;for(int s=1;s<=63;s++)if(t[s]<100)for(const auto& a:m){int v=a.im[s];if(t[v]>t[s]+a.p)t[v]=t[s]+a.p,ok=false;}if(ok)break;}return t;}
bool works(const T&t,int D){for(int s=1;s<=63;s++)if(finish(pc(s),t[s],D)<=100)return true;return false;}
T pairPrices(const M&m){T t;t.fill(999);for(int i=0;i<6;i++)t[1<<i]=0;
 for(int lap=0;lap<15;lap++){bool ok=true;for(int s=1;s<63;s++)if(pc(s)==2)for(const auto&a:m)if(t[s]>t[a.im[s]]+a.p)t[s]=t[a.im[s]]+a.p,ok=false;if(ok)break;}return t;}
int tail(const R& wt,const T&p){int k=0;for(int i:wt)k+=i*(i-1)/2;
 int opt=56-k;for(int s=1;s<63;s++)if(pc(s)==2 && p[s]<999){int pairs=k;for(int i=0;i<6;i++)for(int l=0;l<i;l++)if(p[(1<<i)|(1<<l)]<=p[s])pairs+=wt[i]*wt[l];opt=min(opt,56+p[s]-pairs);}return opt;}
bool pin(const M& m,const T& front,int D){
 for(int E=1;E<63;E++)if(pc(E)==4 && front[E]<60){int lbl[4],k=0;for(int i=0;i<6;i++)if(E>>i&1)lbl[k++]=i;int mask[16]{};for(int s=1;s<16;s++)mask[s]=mask[s&(s-1)]|1<<lbl[first(s)];
   bool all=true;for(int code=0;code<256;code++){int id=code,pt[4];for(int&i:pt)i=lbl[id%4],id/=4;int im[16]{};for(int s=1;s<16;s++)im[s]=im[s&(s-1)]|1<<pt[first(s)];
     if(pc(im[15])==4 || finish(pc(im[15]),2*front[E]+8,D)<=100)continue;
     auto dd=front;bool ok=false;for(int lap=0;lap<64;lap++){bool change=false;for(int s=1;s<16;s++)if(dd[im[s]]>dd[mask[s]]+front[E]+8)dd[im[s]]=dd[mask[s]]+front[E]+8,change=true;
      for(int s=1;s<=63;s++)if(dd[s]<100)for(const auto&a:m)if(dd[a.im[s]]>dd[s]+a.p)dd[a.im[s]]=dd[s]+a.p,change=true;
      if(works(dd,D)){ok=true;break;}if(!change)break;
     }if(!ok){all=false;break;}
   }if(all)return true;
 }return false;
}
R5 digits(string v){R5 r;for(int i=0;i<5;i++)r[i]=v[i]-'0';return r;}
struct Case{vector<int> fam;R5 c,w;};
vector<R5> perm5;
long long checked=0,direct=0,paired=0,pinned=0,fail=0;
void run(const Case& data,int j,ostream& out){
 int dup=0,miss=0,ct[5]{};for(int k:data.c)ct[k]++;for(int i=0;i<5;i++){if(ct[i]==2)dup=i;if(!ct[i])miss=i;}
 if(data.w[dup]<2)return;
 for(R5 b:perm5){R5 binv;for(int i=0;i<5;i++)binv[b[i]]=i;
   int y=binv[dup];R h;for(int i=0;i<5;i++)h[i]=b[i];h[5]=b[y];
   vector<R5> opts;
   if(j==1){if(data.fam.size()>1)continue;opts.push_back(perm5[data.fam.empty()?0:data.fam[0]]);}
   else{for(R5 w0:perm5){bool stays=true;for(int i=0;i<5;i++){int reach=1<<i;for(int t=0;t<5;t++)for(int g:data.fam){int ss=reach;while(ss){int x=first(ss);ss&=ss-1;reach|=1<<perm5[g][x];}}if(!(reach>>w0[i]&1)){stays=false;break;}}if(stays)opts.push_back(w0);}}
   for(R5 w0:opts)for(int twist=0;twist<2;twist++){
     R F;for(int i=0;i<5;i++){int u=binv[w0[i]];F[i]=(u==y&&twist)?5:u;}F[5]=twist?y:5;
     for(int orient=0;orient<2;orient++)for(int last=0;last<6;last++){
        R q;int seen=orient;for(int i=0;i<5;i++){int u=binv[data.c[i]];if(u==y){q[i]=seen%2?5:y;seen++;}else q[i]=u;}q[5]=last;
        M m{G(F,1),G(h,2),G(q,j+1)};
        // All original G_{j-1} generators in the recorded family act after
        // normalization by h, including in a proper six-point configuration.
        for(int id:data.fam){R a;for(int i=0;i<5;i++)a[i]=perm5[id][b[i]];a[5]=perm5[id][b[y]];m.emplace_back(a,2+3+j-1);}
        ++checked;auto fr=before(m);if(works(fr,51)){++direct;continue;}
        auto pp=pairPrices(m);
        for(int split=1;split<data.w[dup];split++){
          R wt;for(int i=0;i<5;i++)wt[i]=data.w[b[i]];wt[y]=split;wt[5]=data.w[dup]-split;
          int D=tail(wt,pp);if(works(fr,D)){++paired;continue;}if(pin(m,fr,D)){++pinned;continue;}
          ++fail;for(int g:data.fam)out<<g<<",";out<<";";for(int i:data.c)out<<i;out<<";";for(int i:data.w)out<<i;out<<";";
          for(int i:F)out<<i;out<<";";for(int i:h)out<<i;out<<";";for(int i:q)out<<i;out<<";";for(int i:wt)out<<i;out<<"\n";
        }
     }
   }
 }
}
int runLift(int argc,char**argv){int j=atoi(argv[1]);R5 a{0,1,2,3,4};do{perm5.push_back(a);}while(next_permutation(a.begin(),a.end()));
 ifstream in(argv[2]);ofstream out(argv[3]);string line;int cases=0;
 while(getline(in,line)){size_t p=line.find("missing fam ");if(p==string::npos)continue;istringstream ss(line.substr(p+12));string token;Case c;while(ss>>token&&token!="h")c.fam.push_back(stoi(token));ss>>token;c.c=digits(token);ss>>token>>token;c.w=digits(token);run(c,j,out);cases++;}
 cout<<"cases "<<cases<<" checked "<<checked<<" direct "<<direct<<" paid "<<paired<<" pin "<<pinned<<" remaining "<<fail<<endl;return 0;}
vector<G> allRows;
struct Count{long long cases=0,ordinary=0,fail=0,trials=0;};
using Post=array<T,5>;
Post after(const M&m){Post p;for(int k=1;k<=4;k++)for(int s=1;s<=63;s++)p[k][s]=pc(s)<=k?0:999;
 for(int k=1;k<=4;k++)for(int t=0;t<64;t++){bool change=false;for(int s=1;s<=63;s++)for(auto&g:m){
 int y=p[k][g.im[s]]+g.p;if(y<p[k][s])p[k][s]=y,change=true;}if(!change)break;}return p;}
bool once(const T& front,const Post&post,const G&r,int D){
 for(int i=1;i<=63;i++)if(front[i]<100){for(int k=1;k<=4;k++)if(finish(k,front[i]+r.p+post[k][r.im[i]],D)<=100)return true;}return false;
}
bool solve(M& m,const R&wt,int depth,Count& stats){
 auto fr=before(m);auto pp=pairPrices(m);int D=tail(wt,pp);if(works(fr,D)||pin(m,fr,D))return true;
 auto po=after(m);struct Search{int cost,pool,target;};vector<Search> options;
 for(int A=1;A<63;A++){bool closed=true;for(auto&g:m)if(g.im[A]&~A){closed=false;break;}if(!closed)continue;
   int e=0;for(int i=0;i<6;i++)if(A>>i&1)e+=wt[i]-1;options.push_back({2+e,A,63^A});}
 sort(options.begin(),options.end(),[](Search a,Search b){if(a.cost!=b.cost)return a.cost<b.cost;return pc(a.pool)>pc(b.pool);});
 for(auto [cost,A,B]:options){bool all=true;for(const auto& r:allRows){if(!(r.im[A]&B))continue;int k=pc(r.im[63]);if(finish(k,1+cost,D)<=100)continue;++stats.trials;
   auto x=r;x.p=cost;if(once(fr,po,x,D))continue;m.push_back(x);
   auto ff=before(m);bool good=works(ff,D);if(!good){int better=tail(wt,pairPrices(m));good=works(ff,better)||pin(m,ff,better);}
   if(!good && depth>1)good=solve(m,wt,depth-1,stats);m.pop_back();if(!good){all=false;break;}
 }if(all)return true;}return false;
}
int runGates(int argc,char**argv){int j=atoi(argv[1]),depth=atoi(argv[2]);ifstream in(argv[3]);ofstream out(argv[4]);string line;
 vector<R5> per;R5 t{0,1,2,3,4};do{per.push_back(t);}while(next_permutation(t.begin(),t.end()));
 for(int i=0;i<46656;i++){int v=i;R a;for(int& x:a)x=v%6,v/=6;G g(a,1);if(pc(g.im[63])>=4)allRows.push_back(g);}
 Count x;while(getline(in,line)){istringstream ss(line);vector<string> f;string a;while(getline(ss,a,';'))f.push_back(a);R F,h,q,w;
 for(int i=0;i<6;i++)F[i]=f[3][i]-'0',h[i]=f[4][i]-'0',q[i]=f[5][i]-'0',w[i]=f[6][i]-'0';
 M m{G(F,1),G(h,2),G(q,j+1)};istringstream fam(f[0]);while(getline(fam,a,','))if(!a.empty()){int idx=stoi(a);R r;for(int i=0;i<6;i++)r[i]=per[idx][h[i]];m.emplace_back(r,j+4);}
 ++x.cases;if(!solve(m,w,depth,x)){++x.fail;out<<line<<"\n";}if(x.cases%1000==0)cerr<<x.cases<<" cases "<<x.trials<<" gates "<<x.fail<<" unresolved"<<endl;
 }cout<<x.cases<<" tested "<<x.trials<<" trials "<<x.fail<<" fail"<<endl;return 0;}

int main(int argc,char**argv){
  if(finish(3,1+(1+5+1),51)>100)throw std::runtime_error("uncovered low-rank six-point exit");
  if(argc==5 && std::string(argv[1])=="lift")return runLift(argc-1,argv+1);
  if(argc==6 && std::string(argv[1])=="gate")return runGates(argc-1,argv+1);
  throw std::runtime_error("use lift j input residual or gate j depth input residual");
}
