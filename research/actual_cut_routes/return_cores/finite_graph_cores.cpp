// Compile with c++ -O2 -std=c++17 finite_graph_cores.cpp -o cores
// Graphs are simple and undirected. Bit i*(i-1)/2+j represents {j,i}, j<i.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using Mask=std::uint32_t;
int edge(int i,int j){if(i<j)std::swap(i,j);return i*(i-1)/2+j;}
bool adjacent(Mask g,int i,int j){return i!=j&&(g>>edge(i,j)&1);}
Mask complete(int n){return (Mask(1)<<(n*(n-1)/2))-1;}
using Chunk=std::array<std::array<Mask,128>,3>;
struct Rename{
 int n;std::vector<Chunk> tables;
 explicit Rename(int width):n(width){
  std::vector<int> p(n);std::iota(p.begin(),p.end(),0);
  do{Chunk table{};int dest[21]{};
   for(int i=0;i<n;i++)for(int j=0;j<i;j++)dest[edge(i,j)]=edge(p[i],p[j]);
   for(int k=0;k<3;k++)for(int m=1;m<128;m++){
    int bit=7*k+__builtin_ctz((unsigned)m);
    table[k][m]=table[k][m&(m-1)]|(bit<n*(n-1)/2?Mask(1)<<dest[bit]:0);
   }
   tables.push_back(table);
  }while(std::next_permutation(p.begin(),p.end()));
 }
 Mask canonical(Mask g)const{
  Mask best=g;const int a=g&127,b=g>>7&127,c=g>>14&127;
  for(auto& t:tables)best=std::min(best,t[0][a]|t[1][b]|t[2][c]);return best;
 }
};
bool hom(int n,Mask g,int m,Mask h){
 std::array<int,7> order{},degree{},to{};std::iota(order.begin(),order.end(),0);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)degree[i]+=adjacent(g,i,j);
 std::sort(order.begin(),order.begin()+n,[&](int a,int b){return degree[a]>degree[b];});
 auto search=[&](auto&self,int at)->bool{
  if(at==n)return true;int v=order[at];
  for(int x=0;x<m;x++){
   bool ok=true;for(int i=0;i<at;i++)if(adjacent(g,v,order[i])&&!adjacent(h,x,to[order[i]])){ok=false;break;}
   if(ok){to[v]=x;if(self(self,at+1))return true;}
  }return false;
 };return search(search,0);
}
Mask eraseVertex(int n,Mask g,int omit){
 Mask h=0;for(int i=0;i<n;i++)if(i!=omit)for(int j=0;j<i;j++)if(j!=omit&&adjacent(g,i,j))
  h|=Mask(1)<<edge(i-(i>omit),j-(j>omit));return h;
}
struct Core{int n;Mask g;int chi;};
int main(){
 std::vector<std::set<Mask>> graphs(8);graphs[0].insert(0);
 std::vector<Core> cores;
 const unsigned expected[]={1,1,2,4,11,34,156,1044};
 for(int n=1;n<=7;n++){
  Rename rename(n);for(Mask g:graphs[n-1])for(int v=0;v<1<<(n-1);v++){
   Mask h=g|(Mask(v)<<((n-1)*(n-2)/2));graphs[n].insert(rename.canonical(h));}
  assert(graphs[n].size()==expected[n]);int count=0;
  for(Mask g:graphs[n]){
   bool selfCore=true;for(int z=0;z<n;z++)if(hom(n,g,n-1,eraseVertex(n,g,z))){selfCore=false;break;}
   if(!selfCore)continue;int chi=1;while(!hom(n,g,chi,complete(chi)))chi++;
   cores.push_back({n,g,chi});count++;
  }
  std::cout<<"vertices "<<n<<" unlabeled "<<graphs[n].size()<<" new cores "<<count<<"\n";
 }
 for(auto& c:cores)std::cout<<"core n="<<c.n<<" mask="<<c.g<<" chi="<<c.chi<<"\n";
 for(int r=2;r<=7;r++){
  int root=-1,n=0;while(n<(int)cores.size()&&cores[n].n<=r){if(cores[n].n==r&&cores[n].g==complete(r))root=n;++n;}assert(root>=0);
  std::vector<std::vector<int>> below(n);
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&hom(cores[j].n,cores[j].g,cores[i].n,cores[i].g)){
    assert(!hom(cores[i].n,cores[i].g,cores[j].n,cores[j].g));below[i].push_back(j);}
  std::vector<std::map<int,int>> memo(n); // waiting slope -> smallest offset
  auto rec=[&](auto&self,int v)->const std::map<int,int>&{
   if(!memo[v].empty())return memo[v];int factor=cores[v].chi-2;
   if(factor<=0){memo[v][0]=0;return memo[v];}
   for(int z:below[v])for(auto [prev,offset]:self(self,z)){
    int s=prev+factor,b=offset+factor*(cores[v].n-1);
    auto it=memo[v].find(s);if(it==memo[v].end()||b<it->second)memo[v][s]=b;
   }
   return memo[v];
  };
  const auto& waiting=rec(rec,root);int L=waiting.rbegin()->first;
  int b=1000000;for(auto [s,k]:waiting)b=std::min(b,k+(L-s)*r);
  L+=r-1;b+=r*(r-1)/2;
  std::cout<<"rank "<<r<<" bound t+"<<L<<"*(t+N)-"<<b
           <<" (sharp affine envelope already at T="<<r<<" : "<<(b==waiting.rbegin()->second+r*(r-1)/2?"yes":"no")<<")\n";
 }
return 0;
}
