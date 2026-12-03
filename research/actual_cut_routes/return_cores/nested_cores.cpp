// Endpoint graphs lie on one fixed label set and only lose edges.
#define main enumeration_main
#include "finite_graph_cores.cpp"
#undef main
using Family=std::map<int,int>;
int main(){
 std::vector<std::set<Mask>> graphs(8);graphs[0].insert(0);
 std::vector<std::map<Mask,Core>> core(8);
 for(int n=1;n<=7;n++){
  Rename canon(n),previous(n-1);
  for(Mask g:graphs[n-1])for(int v=0;v<1<<(n-1);v++)graphs[n].insert(canon.canonical(g|(Mask(v)<<((n-1)*(n-2)/2))));
  std::map<Mask,Family> weight;std::vector<Mask> ordered(graphs[n].begin(),graphs[n].end());
  std::sort(ordered.begin(),ordered.end(),[](Mask a,Mask b){return __builtin_popcount(a)<__builtin_popcount(b);});
  for(Mask g:ordered){
   Core c{n,g,1};bool smaller=false;
   for(int i=0;i<n&&!smaller;i++){Mask a=eraseVertex(n,g,i);if(hom(n,g,n-1,a)){c=core[n-1].at(previous.canonical(a));smaller=true;}}
   if(!smaller)while(!hom(n,g,c.chi,complete(c.chi)))c.chi++;
   core[n][g]=c;Family& f=weight[g];if(c.chi<=2){f[0]=0;continue;}
   for(Mask left=g;left;left&=left-1){Mask h=canon.canonical(g^(left&-left));auto d=core[n][h];int fee=(d.n!=c.n||d.g!=c.g)?c.chi-2:0;
    for(auto [s,b]:weight.at(h)){int a=s+fee,v=b+fee*(c.n-1);if(!f.count(a)||f.at(a)>v)f[a]=v;}}
  }
  if(n>1){auto f=weight.at(complete(n));int slope=f.rbegin()->first,best=999;
   for(auto [s,b]:f)best=std::min(best,b+(slope-s)*n);
   std::cout<<n<<" same-label slope "<<slope+n-1<<" offset "<<best+n*(n-1)/2<<"\n";}
 }
}
