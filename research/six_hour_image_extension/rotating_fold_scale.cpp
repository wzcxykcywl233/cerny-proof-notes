#include <vector>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>

int main(int argc, char** argv) {
  int m = argc>1?atoi(argv[1]):12;
  if (m%2 || m<2 || m>16) return 2;
  int n=2*m;
  using u = uint32_t;
  uint64_t U=uint64_t(1)<<n;
  u full=u(U-1),L=(u(1)<<m)-1;
  constexpr u even=0x55555555;
  std::vector<uint64_t> seen(U>>6,0);
  if (U<64) seen.resize(1);
  std::vector<u> cur{L},next;
  auto unseen = [&](u s) {
    uint64_t &block=seen[s>>6], mask=uint64_t(1)<<(s&63);
    if (block & mask) return false;
    block|=mask;
    return true;
  };
  unseen(L);
  size_t vertices=1,peak=1;
  for(unsigned t=1;!cur.empty();++t) {
    for(u s:cur){
      if (!(s & (~even))) {
        printf("m=%d e=%u rank=%d seen=%zu peak=%zu\n",m,t,__builtin_popcount(s),vertices,peak);
        return 0;
      }
      u a=((s<<1)&full)|(s>>(n-1));
      u delta=((s>>(m-2)) ^ (s>>(m-1)))&1;
      u b=s ^ ((3u*delta)<<(m-2));
      u f=(s|(s>>m))&L;
      if(unseen(a))next.push_back(a);
      if(unseen(b))next.push_back(b);
      if(unseen(f))next.push_back(f);
    }
    vertices+=next.size();
    peak=std::max(peak,next.size());
    next.swap(cur);
    next.clear();
  }
}
