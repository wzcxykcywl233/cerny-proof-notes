// Independent audit. Labeled orbit marking, pointwise retractions, and
// pullback-graph closure use different tests from finite_graph_cores.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using G=unsigned;
int indexOf(int i,int j){if(i<j)std::swap(i,j);return i*(i-1)/2+j;}
bool edge(G a,int i,int j){return i!=j&&(a>>indexOf(i,j)&1);}
G all(int n){return (G(1)<<(n*(n-1)/2))-1;}
G pulled(int n,G h,const int* f){
 G g=0;for(int i=1;i<n;i++)for(int j=0;j<i;j++)if(edge(h,f[i],f[j]))g|=1u<<indexOf(i,j);return g;
}
bool retracts(int n,G h){
 int f[7];for(int set=1;set<(1<<n)-1;set++){
  auto fill=[&](auto&self,int i)->bool{if(i==n)return true;
   int possible=(set>>i&1)?1<<i:set;
   for(int x=0;x<n;x++)if(possible>>x&1){bool ok=true;for(int j=0;j<i;j++)if(edge(h,i,j)&&!edge(h,x,f[j]))ok=false;
    if(ok){f[i]=x;if(self(self,i+1))return true;}}
   return false;};
  if(fill(fill,0))return true;
 }return false;
}
struct Core{int n;G h;};
int main(){
 std::vector<Core> cores;const int want[]{0,1,2,4,11,34,156,1044};
 for(int n=1;n<=7;n++){
  std::vector<bool> seen(all(n)+1);int count=0;
  for(G g=0;g<=all(n);g++)if(!seen[g]){
   std::array<int,7> p{};std::iota(p.begin(),p.end(),0);
   do{seen[pulled(n,g,p.data())]=true;}while(std::next_permutation(p.begin(),p.begin()+n));
   count++;if(!retracts(n,g))cores.push_back({n,g});
  }assert(count==want[n]);
 }
 assert(cores.size()==18);int ncore=cores.size();
 std::vector<std::vector<bool>> hom(ncore,std::vector<bool>(ncore));
 for(int j=0;j<ncore;j++)for(int n=1;n<=7;n++){
  std::vector<unsigned char> can(all(n)+1);int f[7]{};
  auto mark=[&](auto&self,int i,G cur)->void{
   if(i==n){can[cur]=1;return;}
   for(int u=0;u<cores[j].n;u++){G next=cur;for(int v=0;v<i;v++)if(edge(cores[j].h,u,f[v]))next|=1u<<indexOf(i,v);
    f[i]=u;self(self,i+1,next);}
  };mark(mark,0,0);
  for(G bit=1;bit<=all(n);bit<<=1)for(G a=0;a<=all(n);a+=bit*2)for(G x=0;x<bit;x++)can[a+x]|=can[a+x+bit];
  for(int i=0;i<ncore;i++)if(cores[i].n==n)hom[i][j]=can[cores[i].h];
 }
 std::vector<int> chi(ncore,8);for(int i=0;i<ncore;i++)for(int j=0;j<ncore;j++)if(cores[j].h==all(cores[j].n)&&hom[i][j])chi[i]=std::min(chi[i],cores[j].n);
 const int slopes[]{0,0,1,3,6,11,18,34},offsets[]{0,0,1,5,14,34,69,165};
 for(int r=2;r<=7;r++){
  int root=-1;for(int i=0;i<ncore;i++)if(cores[i].n==r&&cores[i].h==all(r))root=i;assert(root>=0);
  int maxAtR=-1,maxSlope=-1,chains=0;
  auto walk=[&](auto&self,int core,int a,int b,std::array<std::pair<int,int>,8> receipts)->void{
   for(int k=std::max(2,chi[core]);k<=r;k++)if(receipts[k].first==0)receipts[k]={a+1,b+k-1};
   if(chi[core]<=2){
    int slope=0,offset=0;for(int k=2;k<=r;k++){slope+=receipts[k].first;offset+=receipts[k].second;}
    maxAtR=std::max(maxAtR,slope*r-offset);maxSlope=std::max(maxSlope,slope);chains++;return;
   }
   for(int j=0;j<ncore;j++)if(j!=core&&cores[j].n<=r&&hom[j][core]){
    assert(!hom[core][j]);self(self,j,a+1,b+cores[core].n-1,receipts);
   }
  };
  walk(walk,root,0,0,{});assert(maxSlope==slopes[r]&&maxSlope*r-maxAtR==offsets[r]);
  std::cout<<"r="<<r<<" chains="<<chains<<" slope="<<maxSlope<<" offset="<<maxSlope*r-maxAtR<<"\n";
 }
return 0;
}
