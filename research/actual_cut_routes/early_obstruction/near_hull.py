"""Price of an abstract two-species rank-one mean for arbitrary integer outputs."""
from fractions import Fraction

def hull_threshold(r,k,h,threshold):
    # x-coordinate = imbalance; y-coordinate = weighted mass.
    points = {}
    for x in range(k+1):
        for y in range(r-k+1):
            w=(h+1)*x+h*y
            if w<=threshold:
                continue
            d=(r-k)*x-k*y
            points[d]=min(points.get(d,w),w)
    hull=[]
    for a in sorted(points.items()):
        while len(hull)>=2:
            p,q=hull[-2:]
            if (q[0]-p[0])*(a[1]-p[1])-(q[1]-p[1])*(a[0]-p[0])>0:break
            hull.pop()
        hull.append(a)
    for i,(d,w) in enumerate(hull):
        if d==0:
            return Fraction(w), (hull[i],)
        if d>0 and i:
            prev,z=hull[i-1]
            return Fraction(d*z-prev*w,d-prev),(hull[i-1],hull[i])
    raise AssertionError(hull)

def steps(r,k,h):
    t=Fraction(0);n=r*h+k;out=[]
    while t<n:
        t,f=hull_threshold(r,k,h,t)
        out.append((t,f))
    return out

if __name__=='__main__':
    for r in (10,20,30,40,60,80):
        for k in (r//2, r//2-1, r//3):
            for h in (max(1,r//8),r//2,r,2*r,r*r):
                z=steps(r,k,h)
                print(r,k,h,len(z),round(len(z)/r,2),flush=True)
