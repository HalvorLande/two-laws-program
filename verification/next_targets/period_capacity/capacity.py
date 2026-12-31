"""Exact counts for deterministic unary outputs. Uses only integer arithmetic."""
from functools import lru_cache


@lru_cache(None)
def borders(m,k):
    """Multiplicities of complete nonempty proper border-length sets."""
    if k == 0:
        return {():1}
    exact,larger = {},{}
    for b in range(k-1,0,-1):
        for sub,count in borders(m,b).items():
            if 2*b > k and 2*b-k not in sub:
                continue
            chain = (b,)+sub
            count *= m**max(0,k-2*b)
            count -= larger.get(chain,0)
            assert count >= 0
            if count:
                exact[chain] = count
                for i in range(1,len(chain)):
                    smaller = chain[i:]
                    larger[smaller] = larger.get(smaller,0)+count
    exact[()] = m**k-sum(exact.values())
    assert exact[()] >= 0
    return exact


@lru_cache(None)
def primitive(m,p):
    return m**p-sum(primitive(m,d) for d in range(1,p) if p%d == 0)


def saturated(m,q):
    """Number of distinct infinite output streams."""
    result = 0
    for p in range(1,q+1):
        result = m*result+primitive(m,p)
    return result


def capacity(m,q,D):
    """Number of distinguishable length-D words from <=q states."""
    assert m >= 1 and q >= 1 and D >= 0
    if m == 1 or D <= q:
        return m**D
    if D >= 2*q-1:
        return saturated(m,q)
    k = D-q
    result = 0
    # For a prefix of length k, call a return at p any occurrence
    # starting at p>0. Include the occurrence at 0 in the full series R.
    # R(z) = 1 + sum_{b in chain} z^(k-b) + z^k/(1-mz).
    # The series of tails avoiding a return is 1 / ((1-mz) R(z)).
    for chain,count in borders(m,k).items():
        periods = [k-b for b in chain]
        a = [1]
        for j in range(1,q+1):
            terms = m*a[-1]-(a[j-k] if j>=k else 0)
            for p in periods:
                if p>j:
                    break
                terms -= a[j-p]
                if j>p:
                    terms += m*a[j-p-1]
            assert terms >= 0
            a.append(terms)
        result += count*(m**q-a[-1])
    return result


def binary_bits(q):
    assert q>=1
    if q<=3:
        return (1,2,4)[q-1]
    return q+(q-2).bit_length()-1


def min_binary_states(N):
    assert N>=0
    lo,hi = 1,max(1,N)
    while lo<hi:
        mid=(lo+hi)//2
        if binary_bits(mid)>=N:
            hi=mid
        else:
            lo=mid+1
    return lo


def earliest(m,q,messages):
    """Return None for unattainable requests. Stop before long overkill deadlines."""
    assert m>=1 and q>=1 and messages>=1
    if messages==1:
        return 0
    if m==1:
        return None
    if m==2 and binary_bits(q)<messages.bit_length()-1:
        return None
    if saturated(m,q)<messages:
        return None
    d=0
    while m**d < messages:
        d+=1
    while capacity(m,q,d)<messages:
        d+=1
    return d


def min_states(m,D,messages):
    assert m>=1 and D>=0 and messages>=1
    if messages>m**D:
        return None
    if messages==1:
        return 1
    # Increase q from a necessary floor. This avoids counting borders with
    # k=D-q near q in a binary search when D is large.
    q=1
    while q*m**q<messages:
        q+=1
    while capacity(m,q,D)<messages:
        q+=1
    return q
