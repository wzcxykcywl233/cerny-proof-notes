#define main base_main
#include "finite_graph_cores.cpp"
#undef main
#include <fstream>
#include <bitset>
#include <string>
struct Info{int omega,chi,id;};
int main(int argc,char**argv){
 const int n=6,N=1<<15;int need=1+(argc>1?std::stoi(argv[1]):15);
 Rename ren(6);std::vector<Info>a(N);std::vector<int> best(N);std::vector<Mask> cache(N,99999);
 auto canon=[&](Mask g)->Mask{if(cache[g]>32767)cache[g]=ren.canonical(g);return cache[g];};
 for(int g=0;g<N;g++){
  int chi=1,omega=1;while(!hom(n,g,chi,complete(chi)))++chi;
  for(int u=1;u<64;u++){bool ok=true;for(int i=0;i<6;i++)for(int j=0;j<i;j++)if((u>>i&u>>j&1)&&!adjacent(g,i,j))ok=false;
   if(ok)omega=std::max(omega,__builtin_popcount((unsigned)u));}
  int id=chi<=2?chi:(chi==3?(omega==2?3:4):(chi==4?(omega==3?5:6):chi+2));a[g]={omega,chi,id};
  if(!g)continue;for(int sub=(g-1)&g;sub;sub=(sub-1)&g)if(a[sub].id<id)best[g]=std::max(best[g],best[sub]);
  best[g]+=omega-1;
 }
 struct Map{
  std::array<unsigned char,6> out;std::array<unsigned char,15> pairs;
 };
 std::vector<Map> maps(46656);std::vector<int> all(46656);
 int endpoints[15][2];for(int i=0;i<6;i++)for(int j=0;j<i;j++)endpoints[edge(i,j)][0]=i,endpoints[edge(i,j)][1]=j;
 for(int c=0;c<46656;c++){all[c]=c;int n=c;auto &b=maps[c];for(auto&x:b.out)x=n%6,n/=6;
  for(int j=0;j<15;j++){int x=b.out[endpoints[j][0]],y=b.out[endpoints[j][1]];b.pairs[j]=x==y?15:edge(x,y);}
 }
 struct Test{unsigned block;int k;};std::vector<Test> tests;int part[6]{};
 auto split=[&](auto&self,int pos,int full)->void{
  if(pos==6){if(full>=2){unsigned same=1u<<15;for(int e=0;e<15;e++)if(part[endpoints[e][0]]==part[endpoints[e][1]])same|=1u<<e;tests.push_back({same,full});}return;}
  for(int x=0;x<=full;x++){part[pos]=x;self(self,pos+1,std::max(full,x+1));}
 };split(split,1,1);
 const int prime=1009;int inv[prime]{};for(int j=1;j<prime;j++)for(int k=1;k<prime;k++)if((j*k)%prime==1){inv[j]=k;break;}
 std::vector<std::array<int,6>> cols;
 for(int i=1;i<729;i++){int code=i;std::array<int,6> c;for(int&x:c){x=code%3;code/=3;if(x==2)x=-1;}
  int non=0;for(auto x:c)if(x){non=x;break;}if(non>0)cols.push_back(c);}
 auto linear=[&](const std::vector<int>&good,unsigned common){
  for(auto &col:cols){unsigned target=0;for(int i=0;i<6;i++)if(col[i])target|=1u<<i;if(!(target&common))continue;
   std::array<std::array<int,6>,6> basis{};int rank=0;
   auto add=[&](std::array<int,6> v)->bool{
    for(int i=0;i<6;i++)if(v[i]){if(!basis[i][i]){int z=inv[v[i]];for(int j=i;j<6;j++)basis[i][j]=v[j]*z%prime;return true;}
     int z=v[i];for(int j=i;j<6;j++)v[j]=(v[j]+prime*prime-z*basis[i][j])%prime;
    }return false;};
   for(int m:good){std::array<int,6> v;for(int j=0;j<6;j++)v[j]=(col[maps[m].out[j]]+prime)%prime;
    if(add(v)&&++rank==6)break;}
   if(rank<6&&add({1,1,1,1,1,1}))common&=~target;if(!common)break;
  }return common;
 };
 using Bits=std::bitset<512>;
 long long testedFamilies=0,unpaidFamilies=0,coveredTerminals=0;
 auto cover=[&](const std::vector<int>& live,const std::vector<Mask>& path,int budget)->bool{
  if(live.size()>512)return false;
  int n=live.size();Bits present;std::vector<std::array<unsigned char,64>> actions(n);
  for(int i=0;i<n;i++){auto&b=maps[live[i]];bool id=true;for(int j=0;j<6;j++)if(b.out[j]!=j)id=false;if(id)present.set(i);
   for(int U=1;U<64;U++)actions[i][U]=actions[i][U&(U-1)]|1<<b.out[__builtin_ctz((unsigned)U)];}
  std::vector<Bits> obligations;
  auto insert=[&](Bits mask){if((mask&present).any())return;
   for(auto&b:obligations)if((b&mask)==b)return;
   obligations.erase(std::remove_if(obligations.begin(),obligations.end(),[&](auto b){return (b&mask)==mask;}),obligations.end());obligations.push_back(mask);
  };
  for(size_t j=1;j<path.size();j++)for(int e=0;e<15;e++)if((path[j-1]>>e&1)&&!(path[j]>>e&1)){
   Bits b;for(int i=0;i<n;i++)if(!(path[j-1]>>maps[live[i]].pairs[e]&1))b.set(i);insert(b);}
  for(auto partition:tests)for(int X=1;X<64;X++)if(__builtin_popcount((unsigned)X)==partition.k){
   unsigned edges=0;for(int e=0;e<15;e++)if((X>>endpoints[e][0]&1)&&(X>>endpoints[e][1]&1))edges|=1<<e;
   if(edges&partition.block)continue;Bits b;for(int i=0;i<n;i++)for(unsigned p=edges;p;p&=p-1)
    if(partition.block>>maps[live[i]].pairs[__builtin_ctz(p)]&1){b.set(i);break;}insert(b);
  }
  auto paid=[&](const Bits& use){
   int d[64];std::fill(d,d+64,1000);d[63]=0;int queue[64]{63},last=1;
   for(int z=0;z<last;z++){int mask=queue[z];if(d[mask]>=budget)continue;
    for(int i=0;i<n;i++)if(use.test(i)){int y=actions[i][mask];if(d[y]!=1000)continue;d[y]=d[mask]+1;
     if(__builtin_popcount((unsigned)y)==1)return true;queue[last++]=y;}
   }return false;
  };
  const auto base=obligations;
  for(int q=0;q<6;q++){
   obligations=base;for(int x=0;x<6;x++){Bits b;for(int i=0;i<n;i++)if(maps[live[i]].out[x]==q)b.set(i);insert(b);}
   auto self=[&](auto&rec,Bits use)->bool{
    ++testedFamilies;if(paid(use))return true;Bits next;int size=n+1;
    for(auto&b:obligations)if((use&b).none()&&(int)b.count()<size){size=b.count();next=b;}
    if(size==0)return true;
    if(size>n){
     // Columns distinguish further necessary physical letters, even after all
     // currently listed exact-pair and Pin obligations have been met.
     for(auto &col:cols)if(col[q]){
      std::array<std::array<int,6>,6> basis{};
      auto reduce=[&](std::array<int,6> v,bool add)->bool{
       for(int j=0;j<6;j++)if(v[j]){if(!basis[j][j]){if(add){int f=inv[v[j]];for(int k=j;k<6;k++)basis[j][k]=v[k]*f%prime;}return true;}
        int f=v[j];for(int k=j;k<6;k++)v[k]=(v[k]+prime*prime-f*basis[j][k])%prime;}return false;};
      auto vec=[&](int i){std::array<int,6> v;for(int a=0;a<6;a++)v[a]=(prime+col[maps[live[i]].out[a]])%prime;return v;};
      for(int i=0;i<n;i++)if(use.test(i))reduce(vec(i),true);if(!reduce({1,1,1,1,1,1},false))continue;
      for(int i=0;i<n;i++)if(reduce(vec(i),false))next.set(i);size=next.count();break;
     }
     if(size>n){++unpaidFamilies;return false;}
    }
    for(int i=0;i<n;i++)if(next.test(i)){auto newer=use;newer.set(i);if(!rec(rec,newer))return false;}
    return true;
   };
   if(!self(self,present))return false;
  }return true;
 };

 long long linearFail[8]{},count[8]{},pinFail[8]{},exactFail[8]{},reachFail[8]{},terminal=0,trueStates=0;std::vector<Mask> path{32767};
 auto walk=[&](auto&self,int g,int score,const std::vector<int>& live,const std::vector<int>&syms)->void{
  int top=score+a[g].omega-1;if(top>=need){if(cover(live,path,need-1)){coveredTerminals++;return;}terminal++;
   if(terminal<=12){std::cout<<"candidate ";for(auto x:path)std::cout<<x<<" ";std::cout<<"maps "<<live.size()<<std::endl;}
   if(terminal)throw 1;return;}
  std::vector<unsigned short> pull(live.size());for(int i=0;i<(int)live.size();i++){int z=0;for(int e=0;e<15;e++)if(g>>maps[live[i]].pairs[e]&1)z|=1<<e;pull[i]=z;}
  for(int sub=(g-1)&g;sub;sub=(sub-1)&g){if(a[sub].id>=a[g].id||top+best[sub]<need)continue;
   std::vector<int> stabilizer;bool canonical=true;
   for(int ix:syms){auto&t=ren.tables[ix];Mask z=t[0][sub&127]|t[1][sub>>7&127]|t[2][sub>>14&127];if(z<(Mask)sub){canonical=false;break;}if(z==(Mask)sub)stabilizer.push_back(ix);}
   if(!canonical)continue;
   int level=path.size();count[level]++;std::vector<int> good;unsigned from[15]{},point[6]{};
   for(int i=0;i<(int)live.size();i++)if((sub&~pull[i])==0){auto&b=maps[live[i]];good.push_back(live[i]);
    for(int e=0;e<15;e++)from[e]|=1u<<b.pairs[e];for(int x=0;x<6;x++)point[x]|=1u<<b.out[x];}
   unsigned common=63;for(unsigned src:point)common&=src;if(!common){reachFail[level]++;continue;}
   bool skip=false;for(size_t j=0;j<path.size();j++){int old=path[j],next=j+1<path.size()?path[j+1]:sub;
    for(int e=0;e<15;e++)if((old>>e&1)&&!(next>>e&1)&&!(from[e]&~(unsigned)old))skip=true;}
   if(skip){exactFail[level]++;continue;}
   for(auto x:tests){int h=0;for(int e=0;e<15;e++)if(!(from[e]&x.block))h|=1<<e;
    if(a[h].omega>=x.k){skip=true;break;}}
   if(skip){pinFail[level]++;continue;}
   if(good.size()<=100&&!linear(good,common)){linearFail[level]++;continue;}
   trueStates++;path.push_back(sub);self(self,sub,top,good,stabilizer);path.pop_back();
  }
 };
 std::vector<int> sym(ren.tables.size());std::iota(sym.begin(),sym.end(),0);try{walk(walk,32767,0,all,sym);}catch(int){}
 for(int i=1;i<8;i++)std::cout<<i<<" tried "<<count[i]<<" reach "<<reachFail[i]<<" exact "<<exactFail[i]<<" pin "<<pinFail[i]<<" span "<<linearFail[i]<<"\n";
 std::cout<<"upper "<<best[32767]<<" terminals "<<terminal<<" covered "<<coveredTerminals<<" tested menus "<<testedFamilies<<" unpaid menus "<<unpaidFamilies<<" allowed "<<trueStates<<std::endl;
 return terminal?1:0;
}
