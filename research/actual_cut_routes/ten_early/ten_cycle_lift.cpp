#define main other
#include "ten_raw_gates.cpp"
#undef main
using P=R5;
std::vector<R> lifts(P p,int y){
 std::vector<R> rows;int mask=0;for(int i=0;i<5;i++)if(p[i]==y)mask|=1<<i;
 for(int sub=mask;;sub=(sub-1)&mask){for(int z=0;z<6;z++){R r{};for(int i=0;i<5;i++)r[i]=(sub>>i&1)?5:p[i];r[5]=z;rows.push_back(r);}if(!sub)break;}return rows;
}
int main(){
 std::vector<R> weights;R w{};
 auto gen=[&](auto&self,int i,int v)->void{if(i==6){if(v==0)weights.push_back(w);return;}for(int a=1;a<=v-5+i;a++)w[i]=a,self(self,i+1,v-a);};gen(gen,0,10);
 P cyc{1,2,3,4,0};long long n=0,done=0,pays=0,pins=0,left=0;
 for(int y=0;y<5;y++){R h{0,1,2,3,4,y};P c{0,1,2,3,4};c[(y+4)%5]=y;
 for(const R&g:lifts(cyc,y))for(const R&a:lifts(c,y)){
  n++;M m{G(h,2),G(g,3),G(a,6)};auto fr=before(m);if(works(fr,42)){done++;continue;}
  auto pp=pairPrices(m);for(auto&w:weights){int D=tail(w,pp);if(works(fr,D)){pays++;continue;}
   if(pin(m,fr,D)){pins++;continue;}left++;if(left<10){for(int i:g)cout<<i;cout<<" ";for(int i:a)cout<<i;cout<<" ";for(int i:w)cout<<i;cout<<"\n";}
  }
 }}
 std::cout<<n<<" cases, "<<done<<" direct, "<<pays<<" weighted, "<<pins<<" pins, "<<left<<" unpaid\n";
}
