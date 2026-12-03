#define main other
#include "ten_physical_pin.cpp"
#undef main
R conj(const R&g,const R&p){R c;for(int i=0;i<6;i++)c[p[i]]=p[g[i]];return c;}
int main(int argc,char**argv){int inside=std::stoi(argv[1]),shard=std::stoi(argv[2]),mod=std::stoi(argv[3]); 
 R p{0,1,2,3,4,5};std::vector<R> group,perms;do{perms.push_back(p);if(p[5]!=5)continue;
 if(inside ? p[4]==4:((p[3]==3&&p[4]==4)||(p[4]==3&&p[3]==4)))group.push_back(p);
 }while(std::next_permutation(p.begin(),p.end()));std::vector<R>wt;R w;
 auto make=[&](auto&self,int i,int sum)->void{if(i==6){if(!sum)wt.push_back(w);return;}for(int a=1;a<=sum-5+i;a++){w[i]=a;self(self,i+1,sum-a);}};make(make,0,10);
 long long classes=0,ws=0,quick=0,pins=0,bad=0;R5 b{0,1,2,3,4};int idx=-1;
 do{++idx;if(idx%mod!=shard)continue;R h;
  if(inside){for(int i=0;i<5;i++)h[i]=b[i];h[5]=b[4];}
  else{for(int i=0;i<4;i++)h[i]=b[i];h[4]=b[3];h[5]=b[4];}
  bool good=true;std::vector<R> hst;for(auto&p:group){auto c=conj(h,p);if(c<h){good=false;break;}if(c==h)hst.push_back(p);}if(!good)continue;
  for(auto&F:perms){if(inside && F[5]>=4)continue;std::vector<R> stabilizer;bool keep=true;for(auto&p:hst){R c=conj(F,p);if(c<F){keep=false;break;}if(c==F)stabilizer.push_back(p);}if(!keep)continue;
   ++classes;M rows{G(F,1),G(h,2)};auto fr=before(rows);if(works(fr,42)){++quick;continue;}
   for(auto &w:wt){bool wc=true;for(auto&p:stabilizer){R nw;for(int i=0;i<6;i++)nw[p[i]]=w[i];if(nw<w){wc=false;break;}}if(!wc)continue;++ws;
    M m=rows;peel(m,F,h,w,1);int D=tail(w,pairPrices(m));auto d=before(m);if(works(d,D))continue;
    if(pin(m,d,D)||shorterLift(m,w,D,1)){++pins;continue;}
    ++bad;std::cout<<";00000;00000;";for(int k:F)std::cout<<k;std::cout<<";";for(int k:h)std::cout<<k;std::cout<<";";for(int k:F)std::cout<<k;std::cout<<";";for(int k:w)std::cout<<k;std::cout<<"\n";
   }
  }
 }while(std::next_permutation(b.begin(),b.end()));
 std::cerr<<"in "<<inside<<" shard "<<shard<<" classes "<<classes<<" direct "<<quick<<" w "<<ws<<" pin "<<pins<<" residual "<<bad<<std::endl;
}
