from collections import deque
from functools import lru_cache
n=5;rows=[[1,2,3,4,0],[0,1,2,3,0]];F=(1<<n)-1
def count(s):return bin(s).count('1')
def nexts(S,T):
    for a in rows:
        yield sum(1<<v for v in set(a[i] for i in range(n) if S>>i&1)),T
        yield S,sum(1<<i for i in range(n) if T>>a[i]&1)
@lru_cache(None)
def dp(S,T):
    d=count(S&~T)
    if not d:return 0
    layer={(S,T)};seen=set(layer);i=0
    while layer:
        i+=1;layer={v for s,t in layer for v in nexts(s,t)}-seen;seen.update(layer)
        lower=[v for v in layer if count(v[0]&~v[1])<d]
        if lower:return i+min(dp(*v) for v in lower)
    raise AssertionError
print([dp(F,1<<q) for q in range(n)])
q=deque([(F,0)]);seen={F}
while q:
    S,d=q.popleft()
    if count(S)==1:print('optimal',d);break
    for S1,_ in list(nexts(S,0))[::2]:
        if S1 not in seen:seen.add(S1);q.append((S1,d+1))
