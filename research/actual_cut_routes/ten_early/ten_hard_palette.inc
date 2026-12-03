// Hard graphs on the six representative points. All 2^15 undirected graphs and
// all restrictions by their largest clique are summarized once.
struct GraphPalette{
 int induced[64]{},edge[6][6]{};
 unsigned char chi[32768]{},clique[32768]{},hard[7][32768]{};
 GraphPalette(){
  int count=0;for(int i=0;i<6;i++)for(int j=0;j<i;j++)edge[i][j]=edge[j][i]=1<<count++;
  for(int s=1;s<64;s++)for(int i=0;i<6;i++)if(s>>i&1)for(int j=0;j<i;j++)if(s>>j&1)induced[s]|=edge[i][j];
  for(int g=0;g<32768;g++){
   int dp[64]{};for(int s=1;s<64;s++){
     if((g&induced[s])==induced[s])clique[g]=std::max<int>(clique[g],pc(s));
     if(!(g&induced[s])){dp[s]=1;continue;}
     int best=7,root=s&-s;for(int v=s;v;v=(v-1)&s)if((v&root)&&!(g&induced[v]))best=std::min(best,1+dp[s^v]);dp[s]=best;
   }chi[g]=dp[63];for(int lim=clique[g];lim<=6;lim++)hard[lim][g]=chi[g];
  }
  for(int lim=1;lim<=6;lim++)for(int b=1;b<32768;b<<=1)for(int g=0;g<32768;g++)if(g&b)hard[lim][g]=std::max(hard[lim][g],hard[lim][g^b]);
 }
};
const GraphPalette palette;
using Bills=std::array<int,7>;
Bills universal(const T&front,const T&pp,int D){
 Bills B;B.fill(D);int paid[64],n=0;
 for(int U=1;U<64;U++)if(front[U]<D){
   int k=pc(U);for(int i=std::max(2,k+1);i<=6;i++)B[i]=std::min(B[i],front[U]);
   if(k>=2)paid[n++]=U;
 }
 int graph=32767,remove[64]{};for(int i=0;i<6;i++)for(int j=0;j<i;j++){
  int c=pp[(1<<i)|(1<<j)];if(c<=D)remove[c]|=palette.edge[i][j];
 }
 for(int t=0;t<D;t++){
  graph&=~remove[t];int lim=6;for(int k=2;k<=6;k++)if(B[k]<=t){lim=k-1;break;}
  for(int a=0;a<n;a++){
   int U=paid[a],nU=pc(U),fee=front[U];int chrom=palette.hard[lim][graph&palette.induced[U]];
   for(int k=std::max(2,chrom);k<=nU;k++)B[k]=std::min(B[k],t+11-k+fee);
  }
  for(int k=3;k<=6;k++)B[k]=std::min(B[k],B[k-1]);
 }
 return B;
}
bool globalPay(const T&front,const T&pp,const Bills&B){
 int tail[7]{};for(int k=2;k<=6;k++)tail[k]=tail[k-1]+B[k];
 for(int U=1;U<=63;U++)if(front[U]<=81){
   int k=pc(U);if(front[U]+tail[k]<=81)return true;
   if(k>=3)for(int a=U;a;a&=a-1)for(int b=a&(a-1);b;b&=b-1){
     int p=(a&-a)|(b&-b);if(front[U]+pp[p]+tail[k-1]<=81)return true;
   }
 }return false;
}
