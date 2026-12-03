from itertools import permutations, product
P=list(permutations(range(6)))
def action(row):
 a=[0]*64
 for s in range(1,64):a[s]=a[s&(s-1)]|(1<<row[(s&-s).bit_length()-1])
 return a
def value(menu):
 dist=[999]*64;dist[63]=1;q=[63]
 for s in q:
  for r,c,domain in menu:
   if s&~domain: continue
   z=r[s];v=dist[s]+c
   if v<dist[z]:dist[z]=v;q.append(z)
 return min([dist[1<<x] for x in range(6)]+
  [t+34 for s,t in enumerate(dist) if bin(s).count('1')==2]+
  [2*t+41 for s,t in enumerate(dist) if bin(s).count('1')==3]+
  [4*t+53 for s,t in enumerate(dist) if bin(s).count('1')==4])
known={g:action(g) for g in P}
p=(1,2,3,4,5,0);h=(1,1,2,3,4,5)
basic=[(known[p],2,63),(action(h),5,63)]
ex=[(s,v) for s in P for v in [value(basic+[(known[s],1,63)])] if v>64]
print('sigma hard',len(ex),ex[:10],flush=True)
cases=residual=0
for sigma,v in ex:
 fold=tuple(sigma.index(p[x]) for x in range(6));f2=tuple(p[z] for z in fold)
 for thick in range(64):
  if bin(thick).count('1')>3:continue
  fixed=sum(1<<x for x in range(6) if not (thick>>p[x])&1)
  m=basic+[(known[sigma],1,63),(known[fold],1,fixed)]
  if value(m)<=64:continue
  for cand in P:
   if any((fixed>>x)&1 and cand[x]!=f2[x] for x in range(6)):continue
   cases+=1
   m1=m+[(known[cand],3,63)]
   if value(m1)>64:
    residual+=1
    if residual<20:print('remaining',sigma,thick,cand,value(m1),flush=True)
print('squared raw controls',cases,'residual',residual,flush=True)

assert ex == [(tuple(range(6)),66)] and cases==94 and residual==0
