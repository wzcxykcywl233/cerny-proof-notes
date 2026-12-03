#define main original_audit_main
#include "core_audit.cpp"
#undef main
#include <cstdint>
#include <map>
int main(){
 std::vector<std::vector<std::uint16_t>> iso(8);
 std::vector<std::vector<Core>> classes(8),cores(8);
 std::map<std::pair<int,G>,int> colors;
 for(int n=1;n<=7;n++){
  auto& ids=iso[n];ids.assign(all(n)+1,65535);
  for(G g=0;g<=all(n);g++)if(ids[g]==65535){
   int id=classes[n].size();classes[n].push_back({n,g});
   std::array<int,7> p{};std::iota(p.begin(),p.end(),0);
   do{ids[pulled(n,g,p.data())]=id;}while(std::next_permutation(p.begin(),p.begin()+n));
  }
  for(auto G0:classes[n]){G g=G0.h;Core c=G0;bool done=false;
   for(int set=1;set<(1<<n)-1&&!done;set++){
    int to[7]{};auto search=[&](auto&self,int i)->bool{if(i==n)return true;
     int avail=(set>>i&1)?1<<i:set;for(int x=0;x<n;x++)if(avail>>x&1){bool ok=true;
      for(int j=0;j<i;j++)if(edge(g,i,j)&&!edge(g,x,to[j]))ok=false;
      if(ok){to[i]=x;if(self(self,i+1))return true;}}return false;};
    if(search(search,0)){int k=0;for(int j=0;j<n;j++)if(set>>j&1)to[k++]=j;
     G sub=pulled(k,g,to);c=cores[k][iso[k][sub]];done=true;}
   }
   if(!done){int partition[7]{};int chrom=0;
    for(int k=1;k<=n;k++){auto color=[&](auto&self,int i)->bool{if(i==n)return true;
      for(int z=0;z<k;z++){bool ok=true;for(int j=0;j<i;j++)if(partition[j]==z&&edge(g,i,j))ok=false;
       if(ok){partition[i]=z;if(self(self,i+1))return true;}}return false;};
     if(color(color,0)){chrom=k;break;}}
    colors[{n,g}]=chrom;
   }cores[n].push_back(c);
  }
  if(n<2)continue;
  std::vector<int> order(classes[n].size());std::iota(order.begin(),order.end(),0);
  std::sort(order.begin(),order.end(),[&](int a,int b){return __builtin_popcount(classes[n][a].h)<__builtin_popcount(classes[n][b].h);});
  auto solve=[&](int T,bool count){std::vector<int> d(classes[n].size());
   for(int u:order){auto c=cores[n][u];int factor=colors.at({c.n,c.h})-2;if(factor<=0)continue;
    for(G edges=classes[n][u].h;edges;edges&=edges-1){G next=classes[n][u].h^(edges&-edges);int v=ids[next];auto c2=cores[n][v];
     int pay=(c.n!=c2.n||c.h!=c2.h)?factor*(count?1:T-c.n+1):0;d[u]=std::max(d[u],d[v]+pay);}
   }return d[ids[all(n)]]+(count?n-1:(n-1)*T-n*(n-1)/2);};
  int slope=solve(0,true),offset=slope*n-solve(n,false);
  const int wantS[]{0,0,1,3,6,11,18,33},wantB[]{0,0,1,5,14,34,69,159};
  assert(slope==wantS[n]&&offset==wantB[n]);std::cout<<n<<" classes "<<classes[n].size()<<" slope "<<slope<<" offset "<<offset<<"\n";
 }
}
