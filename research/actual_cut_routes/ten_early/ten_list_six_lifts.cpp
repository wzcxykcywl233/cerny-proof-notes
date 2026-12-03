// Robust propagation on the actual six representatives, including the state
// outside the five-point image. Every permitted physical lift is considered.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Row=std::array<int,6>;
using Five=std::array<int,5>;
using MaskSet=std::uint64_t;
struct Move {
    std::array<MaskSet,64> next{};
    int price;
};

Move alternatives(const std::vector<Row>& rows,int price) {
    if(rows.empty())throw std::runtime_error("empty control");
    Move result{};
    result.price=price;
    for(const auto& row:rows){
        int image[64]{};
        for(int mask=1;mask<64;mask++){
            int bit=__builtin_ctz((unsigned)mask);
            image[mask]=image[mask&(mask-1)] | (1<<row[bit]);
            result.next[mask] |= MaskSet(1)<<image[mask];
        }
    }
    return result;
}

struct Letter{Five row;int price;};
Five decode(int n){Five r;for(int& x:r){x=n%5;n/=5;}return r;}

// The highest paid position can decrease. A long sequence of improvements
// could therefore be safely cut short: only certified values are accepted.
bool payable(const std::vector<Move>& moves,int tail) {
    int budget[64];
    for(int i=1;i<64;i++){
        switch(__builtin_popcount((unsigned)i)){
        case 1:budget[i]=81;break;
        case 2:budget[i]=81-tail;break;
        case 3:budget[i]=(81-8-tail)/2;break;
        case 4:budget[i]=(81-22-tail)/4;break;
        default:budget[i]=-1000;
        }
    }
    for(int pass=0;pass<64;pass++){
        bool changed=false;
        for(int i=1;i<64;i++)for(const auto& action:moves){
            int worst=81;
            for(auto left=action.next[i];left;left&=left-1){
                int image=__builtin_ctzll(left);
                worst=std::min(worst,budget[image]);
                if(worst-action.price<=budget[i])break;
            }
            if(worst-action.price>budget[i]){budget[i]=worst-action.price;changed=true;}
        }
        if(budget[63]>=1)return true;
        if(!changed)break;
    }
    return false;
}

Move physicalLift(const Five& action,const Five& inverse,int y,int price,bool quotient) {
    // h maps x=5 and y to the same point. On the other four fibers h is injective.
    Row base{};
    int ambiguous=0;
    for(int i=0;i<5;i++){
        base[i]=inverse[action[i]];
        if(base[i]==y)ambiguous |= 1<<i;
    }
    std::vector<Row> rows;
    for(int sub=ambiguous; ;sub=(sub-1)&ambiguous){
        Row row=base;
        for(int i=0;i<5;i++)if(sub>>i&1)row[i]=5;
        for(int last=0;last<6;last++){
            row[5]=last;
            if(quotient && (last==5?y:last)!=base[y])continue;
            rows.push_back(row);
        }
        if(!sub)break;
    }
    return alternatives(rows,price);
}


using W=std::array<int,6>;
int guaranteedTail(const std::vector<Move>& moves,const W& wt){
 int dist[64];std::fill(dist,dist+64,900);for(int i=0;i<6;i++)dist[1<<i]=0;
 for(int pass=0;pass<16;pass++){bool change=false;for(int mask=1;mask<64;mask++)if(__builtin_popcount((unsigned)mask)==2){
   for(auto &row:moves){int worst=0;for(auto b=row.next[mask];b;b&=b-1)worst=std::max(worst,dist[__builtin_ctzll(b)]);
   if(worst+row.price<dist[mask])dist[mask]=worst+row.price,change=true;}
 }if(!change)break;}
 int kernel=0;for(int a:wt)kernel+=a*(a-1)/2;int D=46-kernel;
 for(int t=0;t<=32;t++){int size=kernel;for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(dist[(1<<i)|(1<<j)]<=t)size+=wt[i]*wt[j];D=std::min(D,46+t-size);}
 return D;
}
int main(int argc,char**argv){
 if(argc<5)throw std::runtime_error("d j type file; type sig or pool");
 int d=atoi(argv[1]),j=atoi(argv[2]),t=d+2,hc=d+1;
 bool pool=std::string(argv[3])=="pool";std::ifstream input(argv[4]);
 if(!input)throw std::runtime_error("missing data");
 std::vector<Five> perms;Five a{0,1,2,3,4};do{perms.push_back(a);}while(std::next_permutation(a.begin(),a.end()));
 long long seen=0,checked=0,bad=0;std::string line;
 while(std::getline(input,line)){
  if(line.empty())continue;std::vector<Letter> letters;std::vector<Five> fam;Five weights{};Five c{};
  if(pool){
   if(line.rfind("missing fam ",0)!=0)continue;std::stringstream ss(line.substr(12));std::string x;
   while(ss>>x && x!="h")fam.push_back(perms[stoi(x)]);
   ss>>x;for(int i=0;i<5;i++)c[i]=x[i]-'0';ss>>x>>x;for(int i=0;i<5;i++)weights[i]=x[i]-'0';
   for(auto&p:fam)letters.push_back({p,t+j-1});letters.push_back({c,t+j});
  }else{
   if(line[0]=='P')continue;std::stringstream ss(line);std::string x;while(std::getline(ss,x,',')){auto pos=x.find(':');if(pos==std::string::npos)throw 2;
    int p=stoi(x.substr(pos+1));letters.push_back({decode(stoi(x.substr(0,pos))),p});}
  }++seen;
  int orbit[5];for(int i=0;i<5;i++){int b=1<<i;for(int a=0;a<5;a++)for(auto&p:fam)for(int k=0;k<5;k++)if(b>>k&1)b|=1<<p[k];orbit[i]=b;}
  for(int y=0;y<5;y++)for(const auto& b:perms){Five bi;Row h;for(int i=0;i<5;i++)bi[b[i]]=i,h[i]=b[i];h[5]=b[y];
   if(pool && weights[b[y]]<2)continue; if(pool&&j>=2){bool okay=true;for(int i=0;i<5;i++)if(!(orbit[i]>>b[b[i]]&1))okay=false;if(!okay)continue;}
   if(pool && d==0){bool ok=true;for(int i=0;i<5;i++){if(!(orbit[i]>>b[b[i]]&1))ok=false;
    if(j==1 && b[b[i]]!=(fam.empty()?i:fam[0][i]))ok=false;}if(!ok)continue;}
   std::vector<Move> all{alternatives({h},hc)};
   for(const auto&l:letters)all.push_back(physicalLift(l.row,bi,y,l.price-hc,false));
   ++checked;if(payable(all,42))continue;
   auto pass=[&](const std::vector<Move>& m){
    if(payable(m,42))return true;
    if(!pool)return false;for(int k=1;k<weights[b[y]];k++){W wt;for(int i=0;i<5;i++)wt[i]=weights[b[i]];
     wt[5]=wt[y]-k;wt[y]=k;if(!payable(m,guaranteedTail(m,wt)))return false;}
    return true;};
   if(pass(all))continue;
   if(d==1 && pool){
    for(const auto&g:perms){if(j==1 && g!=(fam.empty()?perms[0]:fam[0]))continue;bool good=true;
      for(int i=0;i<5;i++)if(!(orbit[i]>>g[i]&1))good=false;if(!good)continue;
      for(int twist=0;twist<2;twist++){Row F;for(int i=0;i<5;i++){int v=bi[g[i]];F[i]=(twist&&v==y?5:v);}F[5]=twist?y:5;
        if(j>=2){int im=0;bool ok=true;for(int i=0;i<5;i++){int v=h[F[F[i]]];im|=1<<v;if(!(orbit[i]>>v&1))ok=false;}if(!ok||im!=31)continue;}
        all.push_back(alternatives({F},1));bool ok=pass(all);all.pop_back();if(ok)continue;
        ++bad;std::cout<<line<<";";for(int v:F)std::cout<<v;std::cout<<";";for(int v:h)std::cout<<v;std::cout<<'\n';
      }
    }continue;
   }
   ++bad;if(bad<=100){std::cout<<"unresolved "<<line<<" y"<<y<<" b";for(int v:b)std::cout<<v;std::cout<<'\n';}
  }
 }std::cout<<"menus "<<seen<<" physical "<<checked<<" bad "<<bad<<std::endl;
}
