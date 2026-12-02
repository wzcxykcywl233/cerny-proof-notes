#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
#include <vector>
using Row=std::array<int,5>;
using Sub=std::array<int,32>;
std::vector<Row> perms;
std::vector<Sub> maps;
std::vector<std::vector<int>> families;
std::set<std::vector<int>> classes;
int conjs[120][120];
Sub build(const Row& row){
 Sub result{};
 for(int s=1;s<32;++s)result[s]=result[s&(s-1)]|(1<<row[__builtin_ctz(s)]);
 return result;
}
int partition(const std::vector<int>& ids,int omit=-1){
 int labels[5]={0,1,2,3,4};
 for(int id:ids)if(id!=omit)for(int i=0;i<5;++i){int a=labels[i],b=labels[perms[id][i]];
 if(a!=b)for(auto &x:labels)if(x==b)x=a;}
 int mask=0;
 for(int x:labels)mask|=1<<x;
 return __builtin_popcount((unsigned)mask);
}
void extend(std::vector<int>& ids,int prev,int components){
 if(components==1){
  for(int id:ids)if(partition(ids,id)==1)return;
  std::vector<int> c=ids,t(ids.size());
  for(int i=0;i<120;++i){for(size_t j=0;j<ids.size();++j)t[j]=conjs[i][ids[j]];std::sort(t.begin(),t.end());c=std::min(c,t);}
  if(classes.insert(c).second)families.push_back(c);return;
 }
 for(int i=prev+1;i<120;++i){ids.push_back(i);int next=partition(ids);if(next<components)extend(ids,i,next);ids.pop_back();}
}
int distance(const std::vector<int>& group,const Sub& f,int P,int F){
 unsigned expanded=0; int dist[32];std::fill(dist,dist+32,9999);dist[31]=0;
 for(;;){int s=-1;
  for(int x=1;x<32;++x)if(!((expanded>>(unsigned)x)&1)&&(s<0||dist[x]<dist[s]))s=x;
  assert(s>=0&&dist[s]<9999);if(!(s&(s-1)))return dist[s];expanded|=unsigned(1)<<s;
  for(int i:group)dist[maps[i][s]]=std::min(dist[maps[i][s]],dist[s]+P);
  dist[f[s]]=std::min(dist[f[s]],dist[s]+F);
 }
}
int main(int argc,char**argv){
 int P=argc>1?atoi(argv[1]):5,F=argc>2?atoi(argv[2]):8;
 Row r{0,1,2,3,4};do{perms.push_back(r);maps.push_back(build(r));}while(std::next_permutation(r.begin(),r.end()));
 for(int i=0;i<120;++i)for(int j=0;j<120;++j){Row t{};for(int k=0;k<5;++k)t[perms[i][k]]=perms[i][perms[j][k]];conjs[i][j]=std::lower_bound(perms.begin(),perms.end(),t)-perms.begin();}
 std::vector<int> ids;extend(ids,0,5);
 int count[5]={};for(auto& g:families)count[g.size()]++;
 printf("minimal transitive generating sets up to conjugacy: %zu = %d %d %d %d\n",families.size(),count[1],count[2],count[3],count[4]);fflush(stdout);
 int best=0,ncases=0;Row witness{};std::vector<int> group;
 for(int j=0;j<3125;++j){
  int c=j;for(int k=0;k<5;++k){r[k]=c%5;c/=5;}Sub f=build(r);if(f[31]==31)continue;
  for(auto&g:families){int v=distance(g,f,P,F);++ncases;if(v>best){best=v;witness=r;group=g;}}
 }
 printf("max %d cases %d examples: f=",best,ncases);for(int k:witness)printf("%d",k);
 for(int g:group){printf(" p=");for(int k:perms[g])printf("%d",k);}puts("");
}
