// Downward complexes of subsets that can be reset by one common word.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>
using FaceMask=std::uint64_t;
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
FaceMask bit(U f){return FaceMask(1)<<f;}
struct Renaming{
 std::array<std::array<FaceMask,256>,8> chunk{};
};
struct Labeling{
 std::vector<Renaming> sym;int width;
 explicit Labeling(int n):width(n){
  std::array<int,6> p{};std::iota(p.begin(),p.end(),0);
  do{FaceMask dest[64]{};U maps[64]{};
   for(U x=0;x<(1u<<n);x++){if(x)maps[x]=maps[x&(x-1)] | 1u<<p[__builtin_ctz(x)];dest[x]=bit(maps[x]);}
   Renaming t;for(int i=0;i<8;i++)for(U m=1;m<256;m++)t.chunk[i][m]=t.chunk[i][m&(m-1)]|dest[8*i+__builtin_ctz(m)];
   sym.push_back(t);
  }while(std::next_permutation(p.begin(),p.begin()+n));
 }
 FaceMask canon(FaceMask f)const{
  int byte[8];for(int j=0;j<8;j++)byte[j]=(f>>(8*j))&255;FaceMask best=f;
  for(auto &p:sym){FaceMask g=p.chunk[0][byte[0]]|p.chunk[1][byte[1]]|p.chunk[2][byte[2]]|p.chunk[3][byte[3]]
   |p.chunk[4][byte[4]]|p.chunk[5][byte[5]]|p.chunk[6][byte[6]]|p.chunk[7][byte[7]];best=std::min(best,g);}
  return best;
 }
};
struct Retraction{U image;std::array<U,64> pre{};};
struct Type{int n;FaceMask faces;bool operator==(const Type&o)const{return n==o.n&&faces==o.faces;}};
struct Node{FaceMask faces;Type core;std::vector<int> next;std::map<int,int> waiting;};
int main(int argc,char**argv){
 int end=argc>1?std::stoi(argv[1]):6;
 std::vector<Labeling> names;std::vector<std::unordered_map<FaceMask,Type>> allTypes(end+1);
 for(int n=1;n<=end;n++){
  names.emplace_back(n);const U all=(1u<<n)-1;FaceMask empty=1;for(int x=0;x<n;x++)empty|=bit(1u<<x);
  std::vector<Node> nodes;std::unordered_map<FaceMask,int> ids;
  auto add=[&](FaceMask f)->int{f=names.back().canon(f);auto j=ids.find(f);if(j!=ids.end())return j->second;
   int id=nodes.size();ids[f]=id;nodes.push_back({f,{0,0},{},{}});return id;};
  add(empty);
  std::vector<Retraction> retracts;
  for(U z=1;z<all;z++){std::array<int,6> p{};
   auto gen=[&](auto&self,int i)->void{
    if(i==n){Retraction r{};r.image=z;
     for(U s=1;s<=all;s++){int x=__builtin_ctz(s);U b=0;for(int j=0;j<n;j++)if(p[j]==x)b|=1<<j;r.pre[s]=r.pre[s&(s-1)]|b;}
     retracts.push_back(r);return;}
    for(int j=0;j<n;j++)if((z>>j&1)&&(!(z>>i&1)||j==i)){p[i]=j;self(self,i+1);}
   };gen(gen,0);
  }
  std::sort(retracts.begin(),retracts.end(),[](auto&a,auto&b){return pc(a.image)>pc(b.image);});
  long long strict=0;int selfCores=0;
  for(size_t i=0;i<nodes.size();i++){
   FaceMask f=nodes[i].faces;Type core{n,f};std::vector<U> maximal;
   for(U s=1;s<=all;s++)if(f&bit(s)){bool max=true;for(U x=all^s;x;x&=x-1)if(f&bit(s|(x&-x))){max=false;break;}if(max)maximal.push_back(s);}
   for(auto&r:retracts){bool ok=true;for(U facet:maximal)if(!(f&bit(r.pre[facet]))){ok=false;break;}
    if(!ok)continue;int k=pc(r.image);U labels[6]{},k0=0;for(int j=0;j<n;j++)if(r.image>>j&1)labels[k0++]=1u<<j;
    FaceMask induced=0;U lift[64]{};for(U v=0;v<(1u<<k);v++){if(v)lift[v]=lift[v&(v-1)]|labels[__builtin_ctz(v)];
     if(f&bit(lift[v]))induced|=bit(v);}
    core=allTypes[k].at(names[k-1].canon(induced));break;
   }
   if(core.n==n)selfCores++;nodes[i].core=core;allTypes[n][f]=core;
   for(U s=1;s<=all;s++)if(!(f&bit(s))){bool ready=true;for(U v=s;v;v&=v-1)if(!(f&bit(s^(v&-v)))){ready=false;break;}
    if(ready){int j=add(f|bit(s));nodes[i].next.push_back(j);}}
   auto& next=nodes[i].next;std::sort(next.begin(),next.end());next.erase(std::unique(next.begin(),next.end()),next.end());
  }
  for(size_t jj=nodes.size();jj-->0;){auto&u=nodes[jj];if(u.next.empty()){u.waiting[0]=0;continue;}
   for(int v:u.next){assert((size_t)v>jj);int ch=!(u.core==nodes[v].core);strict+=ch;
    for(auto [j,off]:nodes[v].waiting){int len=j+ch,b=off+ch*(u.core.n-1);auto it=u.waiting.find(len);
     if(it==u.waiting.end()||it->second>b)u.waiting[len]=b;}
   }
  }
  auto&m=nodes[0].waiting;int lim=m.rbegin()->first,off=100000;
  for(auto [j,b]:m)off=std::min(off,b+(lim-j)*n);
  std::cout<<"n "<<n<<" complexes "<<nodes.size()<<" self-cores "<<selfCores<<" strict edges "<<strict<<" bound t+"<<lim<<"T-"<<off<<std::endl;
 }
}
