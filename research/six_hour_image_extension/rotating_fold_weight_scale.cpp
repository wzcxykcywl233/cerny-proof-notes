#include <vector>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>

int main(int argc, char** argv) {
  int m=argc>1?atoi(argv[1]):12;
  if(m<2||m>16||m%2) return 2;
  using u=uint32_t;
  int n=2*m;
  uint64_t U=uint64_t(1)<<n;
  u full=u(U-1),L=(1u<<m)-1;
  std::vector<uint64_t> closed(std::max<uint64_t>(1,U/64));
  std::vector<u> buckets[3];
  buckets[1].push_back(L);
  size_t vertices=0;
  for(int t=1;;t++) {
    auto& now=buckets[t%3];
    auto& soon=buckets[(t+1)%3];
    auto& next=buckets[(t+2)%3];
    for(u s:now) {
      auto& chunk=closed[s>>6];
      auto tag=uint64_t(1)<<(s&63);
      if(chunk&tag)continue;
      chunk|=tag; vertices++;
      if(!(s&0xaaaaaaaa)) {
        printf("m=%d weighted_e=%d rank=%d seen=%zu\n",m,t,__builtin_popcount(s),vertices);
        return 0;
      }
      u a=((s<<1)&full)|(s>>(n-1));
      u b=s^((3u*(((s>>(m-2))^(s>>(m-1)))&1))<<(m-2));
      u f=(s|(s>>m))&L;
      if(!(closed[a>>6]>>(a&63)&1))next.push_back(a);
      if(!(closed[b>>6]>>(b&63)&1))next.push_back(b);
      if(!(closed[f>>6]>>(f&63)&1))soon.push_back(f);
    }
    now.clear();
  }
}
