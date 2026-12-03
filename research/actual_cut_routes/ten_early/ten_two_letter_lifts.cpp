#include "ten_graph_model.inc"
using Five=R5;
struct Second{
 Context context;Case data;R F,h;int y;std::vector<R> gen;std::vector<std::vector<R>> choices;std::vector<int> prices;
 std::vector<R> lifts(Five p){std::vector<R> result;Five inv;for(int i=0;i<5;i++)inv[h[i]]=i;
  int amb=0;for(int i=0;i<5;i++)if(inv[p[i]]==y)amb|=1<<i;for(int sub=amb;;sub=(sub-1)&amb){
   R r;for(int i=0;i<5;i++)r[i]=(sub>>i&1)?5:inv[p[i]];for(int z=0;z<6;z++)r[5]=z,result.push_back(r);if(!sub)break;}return result;}
 bool fixed(M& m,const R&w){auto fr=before(m);if(works(fr,42))return true;
  auto pp=pairPrices(m);int D=context.exactTail(pp);auto B=universal(fr,pp,D);D=B[2];
  if(globalPay(fr,pp,B)||works(fr,D)||context.intervals(fr,pp,D)||pin(m,fr,D))return true;
  M peeled=m;for(size_t i=0;i<gen.size();i++)peel(peeled,F,gen[i],w,prices[i]-1);peel(peeled,F,h,w,1);
  auto f2=before(peeled);if(works(f2,D))return true;D=std::min(D,tail(w,pairPrices(peeled)));
  auto p2=pairPrices(peeled);D=std::min(D,context.exactTail(p2));B=universal(f2,p2,D);D=B[2];
  if(globalPay(f2,p2,B)||works(f2,D)||context.intervals(f2,p2,D)||pin(peeled,f2,D)||shorterLift(peeled,w,D,1))return true;
  return false;
 }
 void stage(M& m,const R&w,size_t k){if(fixed(m,w))return;
  if(k==choices.size()){std::cout<<";";for(int a:F)std::cout<<a;std::cout<<";";for(int a:h)std::cout<<a;
   for(auto&r:gen){std::cout<<";";for(int a:r)std::cout<<a;}std::cout<<";";for(int a:w)std::cout<<a;std::cout<<"\n";++fail;return;}
  for(auto&r:choices[k]){gen.push_back(r);m.emplace_back(r,prices[k]);stage(m,w,k+1);m.pop_back();gen.pop_back();}
 }
 void run(){for(int i=0;i<5;i++)if(h[i]==h[5])y=i;
  choices.push_back(lifts(data.c));prices.push_back(3);
  for(int k:data.fam){bool present=false;R ff;for(int i=0;i<6;i++)ff[i]=F[F[i]];
   for(auto row:{F,h,ff}){bool ok=true;for(int i=0;i<5;i++)if(h[row[i]]!=perm5[k][i])ok=false;if(ok)present=true;}
   if(!present){choices.push_back(lifts(perm5[k]));prices.push_back(2);}}
  M m{G(F,1),G(h,2)};for(int k:data.fam){R r;for(int i=0;i<6;i++)r[i]=perm5[k][h[i]];m.emplace_back(r,6);}
  context.F=F;context.h=h;
  int used=0;for(int i=0;i<5;i++)if(!(used>>i&1)){int A=1<<i;for(int lap=0;lap<5;lap++)for(int id:data.fam)for(int j=0;j<5;j++)if(A>>j&1)A|=1<<perm5[id][j];
   context.orbits.push_back(A);used|=A;for(int j=0;j<5;j++)if(A>>j&1)context.color[j]=context.orbits.size()-1;}
  for(int i=0;i<5;i++)context.ww[i]=data.w[i];int wdup=data.w[h[y]];for(int z=1;z<wdup;z++){R w;for(int i=0;i<5;i++)w[i]=data.w[h[i]];w[y]=z;w[5]=wdup-z;context.w=w;stage(m,w,0);}
 }
};
int main(int argc,char**argv){Five a{0,1,2,3,4};do{perm5.push_back(a);}while(std::next_permutation(a.begin(),a.end()));
 int start=argc>2?atoi(argv[2]):0,end=argc>3?atoi(argv[3]):99999999;std::ifstream in(argv[1]);std::string line;int count=0;
 while(std::getline(in,line)){if(line.rfind("missing fam ",0)!=0)continue;if(count++<start)continue;if(count>end)break;Second task;
 std::vector<std::string> f;std::string field;std::stringstream parts(line);while(std::getline(parts,field,';'))f.push_back(field);if(f.size()!=3)throw 1;
 std::stringstream ss(f[0].substr(12));while(ss>>field&&field!="h")task.data.fam.push_back(stoi(field));ss>>field;task.data.c=digits(field);ss>>field>>field;task.data.w=digits(field);
 for(int i=0;i<6;i++)task.F[i]=f[1][i]-'0',task.h[i]=f[2][i]-'0';task.run();
 }
 std::cerr<<"rows "<<count<<" start "<<start<<" end "<<end<<" unpaid "<<fail<<"\n";
}
