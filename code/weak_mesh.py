"""Exact checks of nested triangulations and the two original-proof stress tests."""
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict,Counter

def require(test,label):
    if not test:
        raise ArithmeticError(label)

def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))
def det(a,b):
    return a[0]*b[1]-b[0]*a[1]
def cross(a,b,c):
    return det(diff(b,a),diff(c,a))
def avg(a,b):
    return tuple(Q(x+y,2) for x,y in zip(a,b))
def mul(v,m):
    return tuple(x*m for x in v)
def add(x,y):
    return tuple(a+b for a,b in zip(x,y))
def ratio(v,m):
    return tuple(Q(x,m) for x in v)
def edges(t):
    return zip(t,t[1:]+t[:1])
def oriented(a,b,c):
    return (a,b,c) if cross(a,b,c)>0 else (a,c,b)

def start(domain):
    # Integer coordinates scaled by m. The two third vertices are ordered
    # so the persistent triangle keeps its apex next to the chosen endpoint.
    if domain=="square":
        a,b=(0,1),(2,1)
        c,d=(0,2),(2,0)
        other=[(b,(2,2),c),(a,(0,0),d)]
    else:
        a,b=(0,1),(1,1)
        c,d=(0,2),(1,0)
        other=[(a,(0,0),d),(d,(2,0),b)]
    return (2,a,b,[oriented(*t) for t in [(a,b,c),(b,a,d)]+other])

def refine(st):
    m,a,b,tri=st
    new=[]
    for t in tri:
        if a in t and b in t:
            w=next(v for v in t if v!=a and v!=b)
            x,y=(a,b) if w[1]>a[1] else (b,a)
            d,e=add(x,w),add(y,w)
            children=[(mul(x,2),mul(y,2),d),(mul(y,2),e,d),(d,e,mul(w,2))]
        else:
            x,y,z=t
            u,v,w=add(x,y),add(y,z),add(z,x)
            children=[(mul(x,2),u,w),(mul(y,2),v,u),(mul(z,2),w,v),(u,v,w)]
        cells=[oriented(*t1) for t1 in children]
        require(sum(cross(*s) for s in cells)==4*cross(*t),"refinement area")
        new.extend(cells)
    return 2*m,mul(a,2),mul(b,2),new

def validate(st,square=True):
    m,a,b,tri=st
    pairs=defaultdict(list)
    area=0
    for t in tri:
        require(cross(*t)>0 and max(z for x,z in t)-min(z for x,z in t)==1,"strip")
        area+=cross(*t)
        for u,v in edges(t):
            require(min(u)>=0 and (max(u)<=m if square else sum(u)<=m),"domain")
            pairs[tuple(sorted((u,v)))].append(1 if u<v else -1)
    require(area==m*m*(2 if square else 1),"total area")
    require(len(pairs[(a,b)])==2,"central edge")
    for (u,v),signs in pairs.items():
        if len(signs)==2:
            require(sum(signs)==0,"internal orientation")
        else:
            wall=(u[0]==v[0]==0 or u[1]==v[1]==0 or
                  ((u[0]==v[0]==m or u[1]==v[1]==m) if square else sum(u)==sum(v)==m))
            require(wall and len(signs)==1 and max(map(abs,diff(u,v)))<=(2 if square else 1),"boundary")
    return pairs

def gain(p,a,b):
    base=p*a+(1-p)*b
    g,h=max(0,a-base),max(0,b-base)
    return (p+g)/(1+g+h)
def game(x):
    p,q=x
    return gain(p,q,1-q),gain(q,1-p,2*p)
def residual(x):
    return diff(game(x),x)
def coorddot(x,y):
    return sum(a*b for a,b in zip(x,y))

def roots(pts,r):
    # Solve the affine residual equation in closed barycentric coordinates.
    # At rank one, extrema of the zero set are vertices or hits of edges.
    a,b,c=r
    den=cross(*r)
    if den:
        z=[Q(det(u,v),den) for u,v in ((b,c),(c,a),(a,b))]
        if min(z)<0:
            return set()
        return {tuple(sum(w*t for w,t in zip(z,s)) for s in zip(*pts))}
    ans={x for x,y in zip(pts,r) if y==(0,0)}
    for i,j in ((0,1),(1,2),(2,0)):
        u,v=r[i],r[j]
        if det(u,v)==0 and coorddot(u,v)<0:
            k=int(u[0]==0)
            t=Q(u[k],u[k]-v[k])
            ans.add(add(mul(pts[i],1-t),mul(pts[j],t)))
    require(len(ans)<=1,"fixed segment detected")
    return ans

def fixed_check(st):
    m,a,b,tri=st
    validate(st)
    vertices={x:ratio(x,m) for c in tri for x in c}
    vals={x:residual(p) for x,p in vertices.items()}
    hits=Counter()
    for t in tri:
        hits.update(roots([vertices[x] for x in t],[vals[x] for x in t]))
    require(hits==Counter({(Q(2,5),Q(1,2)):2}),"all fixed points")
    # T for the dominant-action game on the same horizontal edge.
    t=lambda x:Q(1,2-x)
    require((t(0)+t(1))/2-t(Q(1,2))==Q(1,12),"dominant map error")
    return len(vertices)

def F(v):
    x,y,z=v
    return (-x*(1+(1-abs(x))/2),-y*(1+(abs(z)-abs(x))/2),-z*(1-(1-abs(z))/2))
def R(v):
    x,y,z=v
    return -y,z,x

def sphere_check(st):
    # One positive face. Reflections supply the other seven.
    m,a,b,tri=st
    sides=validate(st,False)
    vs={u:(Q(u[0],m),Q(m-sum(u),m),Q(u[1],m)) for t in tri for u in t}
    images={u:F(v) for u,v in vs.items()}
    require(all(sum(y)==-1 and max(y)<=0 for y in images.values()),"opposite facet")
    for t in tri:
        require(cross(*[(images[v][0],images[v][2]) for v in t])!=0,"collapse")
    for u,v in sides:
        err=diff(F(avg(vs[u],vs[v])),avg(images[u],images[v]))
        ds=diff(vs[u],vs[v])
        require(-err[0]==ds[0]**2/8 and err[2]==ds[2]**2/8,"midpoint")
        require(coorddot(ds,ds)<=48*max(map(abs,err)),"converse")
    e=max(map(abs,diff(F(avg(vs[a],vs[b])),avg(images[a],images[b]))))
    require(e==Q(1,32),"persistent error")
    require(R(vs[b])==vs[a] and R(R(R(vs[a])))==mul(vs[a],-1),"intersection")

if __name__=="__main__":
    fake=(Q(2,5),Q(1,2))
    exact=(Q(1,3),Q(1,2))
    require(residual(fake)==(0,-Q(1,22)) and residual(exact)==(0,0),"true map")
    p,q=fake
    regret=2*p-(q*(1-p)+(1-q)*2*p)
    require(regret==Q(1,10),"regret")
    print("True fixed point (1/3,1/2). False candidate (2/5,1/2). True residual (0,-1/22). Gain 1/10.")
    print("m   cells-per-domain   square-vertices   only-PL-fixed-point   F-midpoint-error   R-intersection")
    S=start("square")
    P=start("face")
    for k in range(7):
        count=fixed_check(S)
        sphere_check(P)
        print(S[0],len(S[-1]),count,"(2/5,1/2)  1/32  yes")
        if k!=6:
            S,P=refine(S),refine(P)
    print("Every rational check passed.")

