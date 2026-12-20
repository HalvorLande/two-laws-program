"""A44 exact arithmetic for analytic certificates and a bounded stopping test."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

# (win increment, loss decrement, common denominator) of the factors.
OLD = (19,109,8192)
REAL = (933,5211,131072)
REBIT = (243,1293,16384)


def algebra():
    # Same reflections as A43 may be used on a local real dilation.
    for j in range(-200,201):
        x=Q(j,100)
        f=2*x/(1+x*x)
        assert abs(f)<=1
        for s in (-1,1):
            assert 2*(1-s*f)==2*(s-x)**2/(1+x*x)
    for a,b,c in product(range(-5,6),repeat=3):
        assert (a+b)**2+(a+c)**2+(b+c)**2 == a*a+b*b+c*c+(a+b+c)**2
    # Threshold sandwiches by squaring positive quantities.
    assert 2*124**2*2048**2 < ((1737-1024)*24*21)**2
    assert 3*512**2 < ((431-256)*8-512)**2
    assert 2*20000**2 > (4*17071-2*20000)**2
    for spec,p in [(OLD,Q(109,128)),(REAL,Q(1737,2048)),(REBIT,Q(431,512))]:
        gain,loss,K=spec
        assert p*gain==(1-p)*loss and loss<K
        assert Q(gain,2**19) < Q(1,512)
    # Real planar reflections x Z + y X, sampled via rational half-angle.
    points=[((1-t*t)/(1+t*t), 2*t/(1+t*t)) for t in map(Q,range(-3,4))]
    for triple in product(points,repeat=3):
        c2=sum((x*u+y*v)**2 for (x,y),(u,v) in zip(triple,triple[1:]+triple[:1]))
        assert 4*c2==3+sum(x*x-y*y for x,y in triple)**2+sum(2*x*y for x,y in triple)**2
    # In the eigenbasis, randomize both signs independently, including ±I.
    for x,y in product((Q(k,4) for k in range(-4,5)),repeat=2):
        mix={(i,j):(1+i*x)*(1+j*y)/4 for i,j in product((-1,1),repeat=2)}
        assert min(mix.values())>=0 and sum(mix.values())==1
        assert tuple(sum(pair[k]*p for pair,p in mix.items()) for k in (0,1))==(x,y)
    # A predictable prefix of nonfresh tests defeats the constant average price.
    q_free,q_cut=Q(85355,100000),Q(75,100)
    free,cut=Q(854,1000),Q(1737,2048)
    price=(free+cut)/2
    assert (q_free+q_cut)/2 < price < q_free < free
    # Normalize by predictably chosen conditional caps. The denominator is
    # at most one whenever at least half of a prefix is certified fresh.
    eta=Q(1,64)
    for labels in product((free,cut),repeat=8):
        denom=Q(1)
        fresh=0
        for t,b in enumerate(labels,1):
            fresh+=int(b==cut)
            denom*=1+eta*(b-price)
            if 2*fresh>=t:
                assert denom<=1
    print("Dilation, triple average and three exact test-price certificates pass.")


def log_bounds(x):
    # atanh series through z^63 and a rigorous absolute tail.
    x=Q(x)
    z=(x-1)/(x+1)
    assert abs(z)<1
    term=z
    acc=Q(0)
    for j in range(32):
        acc+=2*term/(2*j+1)
        term*=z*z
    error=2*abs(term)/(65*(1-z*z))
    return acc-error,acc+error


def sample(spec,n,m,lam):
    # m is the first sufficient win count to guarantee cash crossing by n.
    g,l,K=spec
    win=log_bounds(Q(K+g,K))
    loss=log_bounds(Q(K-l,K))
    target=log_bounds(Q(4,3))
    two=log_bounds(2)
    assert m*win[0]+(n-m)*loss[0] > target[1]+4*two[1]
    assert (m-1)*win[1]+(n-m+1)*loss[1] < target[0]+4*two[0]
    p=Q(17071,20000)
    log_tail=n*log_bounds(1-p*(1-lam))[1]-(m-1)*log_bounds(lam)[0]
    assert log_tail < -2*log_bounds(5)[1]
    print("n", n, "sufficient wins",m, "log(miss bound) approx",round(float(log_tail),6), "(miss < 4%)")


def tick(t):
    j=(t+2).bit_length()-1
    return 1<<(j+2*j.bit_length()+18)


def move(w,a,scale,step,bit,spec):
    g,l,K=spec
    D=tick(step)
    assert D%scale==0
    w*=D//scale
    a*=D//scale
    delta=g if bit else -l
    units=w//K
    assert 0<w<=a<D and units*l <= a
    next_a=a+delta*units
    next_w=w-((-w*delta)//K)
    assert next_w-next_a <= w-a+g
    assert 0<next_w<=next_a<2*D
    return next_w,next_a,D


def path(spec,n):
    # floor(t*p_C), with p_C=(2+sqrt(2))/4. Deterministic control only.
    w,a,D=24,25,512
    prev=0
    for t in range(n):
        u=t+1
        wins=(2*u+isqrt(2*u*u))//4
        w,a,D=move(w,a,D,t,wins-prev,spec)
        if a>=D:
            return u
        prev=wins
    return None


def adaptive(spec):
    # Enumerate *every* branch, no sampled pseudo-random outcomes.
    # Outcome probability depends on the previous result. A smaller
    # demonstration barrier exercises both stopping and timeout.
    g,l,K=spec
    ceiling=Q(l,g+l)
    barrier=Q(25,512)*Q(101,100)
    def tree(w,a,D,t,prev):
        if Q(a,D)>=barrier:
            return Q(1),Q(a,D)
        if t==12:
            return Q(0),Q(a,D)
        q=ceiling if prev else Q(3,4)
        hit=wealth=Q(0)
        for bit,p in enumerate((1-q,q)):
            child=move(w,a,D,t,bit,spec)
            h,v=tree(*child,t+1,bit)
            hit+=p*h
            wealth+=p*v
        assert hit*barrier<=wealth<=Q(a,D)
        return hit,wealth
    hit,wealth=tree(24,25,512,0,0)
    assert 0<hit<1 and wealth<Q(25,512)
    print("Adaptive finite tree: stopped hit probability",round(float(hit),6), "expected stopped cash",round(float(wealth),7))


if __name__ == "__main__":
    algebra()
    for spec,n,m,lam in [(OLD,1200000,1023258,993),(REAL,200000,170301,984),(REBIT,40000,33956,964)]:
        sample(spec,n,m,Q(lam,1000))
        adaptive(spec)
        t=path(spec,n)
        assert t is not None and t<=n
        print("Balanced deterministic control crosses on round",t)
    assert path(OLD,100000) is None
    # A public equality audit on two independent b-bit receipt registers.
    # Every bit position of the second is critical on the equal pair.
    for horizon,bits in [(1200000,48),(200000,45),(40000,41)]:
        assert tick(horizon-1)==1<<bits
        receipt=(1<<bits)//3
        for omitted in range(bits):
            other=receipt^(1<<omitted)
            visible=(1<<bits)-1-(1<<omitted)
            assert other!=receipt and (other&visible)==(receipt&visible)
    # An upward proxy alone can grow even when physical stake is zero.
    assert move(1,25,tick(0),0,1,REAL)[0]==2
    assert move(1,25,tick(0),0,0,REAL)[0]==1
    print("Rounded shadow bias control passed. Stop on funded cash only.")
