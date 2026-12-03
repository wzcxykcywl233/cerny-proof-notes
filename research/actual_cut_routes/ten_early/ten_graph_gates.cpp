#define main oldMain
#include "ten_priced_six.cpp"
#undef main

struct UseOnce{
  struct Filter{int start;unsigned long long result;};
  std::array<std::vector<Filter>,16> ok;
  UseOnce(const T& f,const Post& p,int D){
    for(int price=1;price<16;price++){
      for(int a=1;a<64;a++)if(f[a]<81){
        unsigned long long dest=0;
        for(int b=1;b<64;b++)for(int k=1;k<=4;k++){
          if(finish(k,f[a]+price+p[k][b],D)<=81){dest|=1ull<<b;break;}
        }
        if(dest)ok[price].push_back({a,dest});
      }
      std::sort(ok[price].begin(),ok[price].end(),[](auto a,auto b){
        return __builtin_popcountll(a.result)>__builtin_popcountll(b.result);});
    }
  }
  bool operator()(const G&g,int p)const{for(auto &v:ok[p])if(v.result>>g.im[v.start]&1)return true;return false;}
};
#include "ten_hard_palette.inc"
struct Context{
 R F,h,w,ww{};
 std::vector<int> orbits;
 int color[5]{};
 bool allowed(const G&g,int price)const{
  if(price>3)return true;
  int out[5]{},image=0;
  for(int i=0;i<5;i++){int a=h[g.f[i]];image|=1<<a;if(color[a]!=color[i])out[color[i]]++;}
  if(price<=2){
   if(image!=31)return false;
   for(int v:out)if(v)return false;
  }else{
   for(int k=0;k<(int)orbits.size();k++){int extraCells=0;for(int i=0;i<5;i++)if(orbits[k]>>i&1)extraCells+=ww[i]>=2;
    if(out[k]>extraCells)return false;}
  }
  return true;
 }
 int priceTail(const T&pp)const{
  int best=tail(w,pp),o=h[5],y=0,inverse[6],cl[5]={1,1,1,1,1};for(int i=0;i<5;i++)if(h[i]==o)y=i;for(int i=0;i<6;i++)inverse[F[i]]=i;
  cl[o]=1+pp[(1<<5)|(1<<y)];
  if(w[y]==1&&w[5]==1)cl[o]=std::min(cl[o],pp[(1<<inverse[y])|(1<<inverse[5])]);
  for(int t=1;t<36;t++){int pairs=0,hit=0;
   for(int i=0;i<5;i++){if(cl[i]<=t)pairs+=ww[i]*(ww[i]-1)/2;else{for(int s=0;s<6;s++)if(h[s]==i)pairs+=w[s]*(w[s]-1)/2;}}
   for(int i=0;i<5;i++)for(int j=0;j<i;j++)if(pp[(1<<i)|(1<<j)]+3<=t){
     pairs+=ww[i]*ww[j];if(color[i]!=color[j])hit|=(1<<color[i])|(1<<color[j]);}
   for(int k=0;k<(int)orbits.size();k++)if(!(hit>>k&1)){int mx=0;for(int s=0;s<5;s++)if(color[s]!=k)mx=std::max(mx,cl[s]);if(mx+1<=t)pairs++;}
   best=std::min(best,45+t-pairs);
  }
  return best;
 }
 // Enumerate actual representative and nonrepresentative pairs once the f-fibers are known.
 void physical(const T& pp,int U[10][10],int cf[10],int cw[10]) const{
  for(int i=0;i<6;i++)cf[i]=F[i];int pos=6;
  for(int a=0;a<6;a++)for(int j=1;j<w[a];j++)cf[pos++]=a;
  for(int i=0;i<10;i++)cw[i]=h[cf[i]];
  for(int i=0;i<10;i++)for(int j=0;j<i;j++){
    int d=1+pp[(1<<cf[i])|(1<<cf[j])];
    if(i<6)d=std::min(d,pp[(1<<i)|(1<<j)]);
    U[i][j]=d;
  }
 }
 int exactTail(const T& pp) const{
  int U[10][10]{},cf[10],cw[10];physical(pp,U,cf,cw);int best=priceTail(pp);
  for(int t=1;t<36;t++){int P=0;for(int i=0;i<10;i++)for(int j=0;j<i;j++)P+=U[i][j]<=t;
   for(int k=0;k<(int)orbits.size();k++){
    bool known=false;int worst=0;
    for(int out=0;out<5;out++)if(color[out]!=k){
      int within=0;
      for(int i=0;i<10;i++)for(int j=0;j<i;j++)if(cw[i]==out&&cw[j]==out)within=std::max(within,U[i][j]);
      worst=std::max(worst,within+1);
    }
    for(int u=5;u<10;u++)if(color[cw[u]]==k)for(int v=0;v<5;v++)if(color[cw[v]]!=k&&U[u][v]<=t)known=true;
    if(!known&&worst<=t)P++;
   }
   best=std::min(best,45-P+t);
  }
  return best;
 }
 bool intervals(const T& fr,const T& pp,int D)const{
  int U[10][10]{},cf[10],cw[10];physical(pp,U,cf,cw);
  int hi[45],lo[45],n=0,H=0;
  for(int i=0;i<10;i++)for(int j=0;j<i;j++){
    int lower=i<6?std::max(1,82-fr[(1<<i)|(1<<j)]):1;
    int upper=std::min(D,U[i][j]);if(lower>upper)return true;
    lo[n]=lower;hi[n]=upper;H=std::max(H,lower);n++;
  }
  bool used[45]{};
  for(int level=1;level<=H;level++){
    int target=-1;for(int i=0;i<45;i++)if(!used[i]&&lo[i]<=level&&hi[i]>=level&&(target<0||hi[i]<hi[target]))target=i;
    if(target<0)return true;used[target]=true;
  }return false;
 }
 bool go(M& m,int depth,Count& st){
  auto fr=before(m);auto pp=pairPrices(m);int D=exactTail(pp);auto B=universal(fr,pp,D);D=B[2];if(globalPay(fr,pp,B)||works(fr,D)||intervals(fr,pp,D)||pin(m,fr,D)||shorterLift(m,w,D,1))return true;
  if(!depth)return false;
  auto po=after(m);UseOnce firstUse(fr,po,D);struct Choice{int A,e,k;bool five;};std::vector<Choice> opts;
  int all=1<<orbits.size();
  for(int mask=1;mask<all-1;mask++){
    int A=0,e=0,k=pc(mask);for(int j=0;j<(int)orbits.size();j++)if(mask>>j&1)A|=orbits[j];
    for(int a=0;a<5;a++)if(A>>a&1)e+=ww[a]-1;
    bool has=false;for(auto&r:m){int dest=r.im[A];for(int b=0;b<6;b++)if((dest>>b&1)&&!(A>>h[b]&1))has=true;}
    if(!has)opts.push_back({A,e,k,true});
  }
  for(int A=1;A<63;A++){bool closed=true;for(auto&r:m)if(r.im[A]&~A){closed=false;break;}if(!closed)continue;
   int e=0;for(int i=0;i<6;i++)if(A>>i&1)e+=w[i]-1;opts.push_back({A,e,0,false});}
  std::sort(opts.begin(),opts.end(),[](auto a,auto b){int ca=a.five?3+a.e-a.k:2+a.e,cb=b.five?3+b.e-b.k:2+b.e;return ca!=cb?ca<cb:pc(a.A)>pc(b.A);});
  for(auto [A,e,k,five]:opts){bool all=true;for(auto&cand:allRows){int out=cand.im[A];
    if(five){int projection=0;for(int b=0;b<6;b++)if(out>>b&1)projection|=1<<h[b];out=projection;}
    int v=pc(out&~A);if(!v)continue;
    int p=five?3+(e-std::max(k,v))/v:2+e/v;
    if(five&&v>e)continue;if(finish(pc(cand.im[63]),1+p,D)<=81||!allowed(cand,p))continue;
    ++st.trials;if(firstUse(cand,p))continue;G g=cand;g.p=p;
    m.push_back(g);auto f2=before(m);bool good=works(f2,D);
    if(!good){auto pp=pairPrices(m);int d=exactTail(pp);auto B=universal(f2,pp,d);d=B[2];good=globalPay(f2,pp,B)||works(f2,d)||intervals(f2,pp,d)||pin(m,f2,d)||shorterLift(m,w,d,1);}
    if(!good&&depth>1)good=go(m,depth-1,st);m.pop_back();
    if(!good){all=false;break;}
   }if(all)return true;
  }
  return false;
 }
 void init(const M&m){
  for(int i=0;i<6;i++)ww[h[i]]+=w[i];
  std::vector<R> sr{F,h};R ff;for(int i=0;i<6;i++)ff[i]=F[F[i]];sr.push_back(ff);
  for(size_t i=3;i<m.size();i++)sr.push_back(m[i].f);
  int used=0;for(int i=0;i<5;i++)if(!(used>>i&1)){int a=1<<i;
   for(int turn=0;turn<6;turn++)for(auto&r:sr)for(int z=0;z<5;z++)if((a>>z)&1)a|=1<<h[r[z]];
   orbits.push_back(a);used|=a;for(int z=0;z<5;z++)if(a>>z&1)color[z]=orbits.size()-1;
  }
 }
};

int main(int argc,char**argv){std::ifstream in(argv[1]);int depth=atoi(argv[2]),need=atoi(argv[3]);std::string s;
 for(int code=0;code<46656;code++){int v=code;R r;for(int&i:r)i=v%6,v/=6;G g(r,1);if(pc(g.im[63])>=4)allRows.push_back(g);}
 Count st;
 while(std::getline(in,s)){if(s.empty()||s[0]!=';')continue;std::stringstream ss(s.substr(1));std::string t;std::vector<R> rows;
  while(std::getline(ss,t,';')){R r;for(int i=0;i<6;i++)r[i]=t[i]-'0';rows.push_back(r);}
  Context c;c.F=rows[0];c.h=rows[1];c.w=rows.back();M m;
  for(size_t i=0;i+1<rows.size();i++)m.emplace_back(rows[i],i==0?1:i==2?3:2);c.init(m);
  if((int)c.orbits.size()!=need)throw std::runtime_error("bad orbit reconstruction");
  for(size_t i=1;i+1<rows.size();i++)peel(m,c.F,rows[i],c.w,i==2?2:1);
  ++st.cases;if(!c.go(m,depth,st)){++st.fail;std::cout<<s<<"\n";}
 }std::cerr<<st.cases<<" cases, "<<st.trials<<" trials, "<<st.fail<<" unpaid\n";
}
