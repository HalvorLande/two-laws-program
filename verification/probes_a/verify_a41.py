"""A41 exact finite controls for the block audit. No external libraries."""
from fractions import Fraction as Q
from itertools import product


def width(j):
    return j + 2*j.bit_length()


def divup(a,b):
    return -(-a//b)


def reserve():
    # Integer tick representation. m is intended stake in eighths of a tick.
    peak = 0
    for B in range(1,33):
        for d in range(-B,B+1):
            for m in range(257):
                gap = divup(m*d,8*B) - (m//8*d)//B
                assert 0 <= gap <= 2
                peak = max(peak,gap)
    assert peak == 2 and divup(5*9,4*11)-(5//4*9)//11 == 2
    assert 9//11 + (-9)//11 == -1
    t = 0
    used = Q(0)
    for j in range(1,81):
        b, length = width(j), 1 << j
        n = divup(2*length-2-t,b)
        if j == 1:
            assert n == 1 and b > length
        assert n <= divup(length,b) <= length//2
        used += Q(2*n,1 << b)
        t += n*b
    assert used < Q(1,2)
    print("B42 gap reaches two ticks. First 80 sweeps charge",float(used),"< 1/2.")


def gates():
    # Hold is zero net. Gate t=1 depends on the first outcome.
    by_active, by_length = [], []
    for x,y in product((0,1), repeat=2):
        d = 2*x-1 + x*(2*y-1)
        by_active.append(Q(d,1+x))
        by_length.append(Q(d,2))
    assert sum(by_active)/4 == -Q(1,4) and sum(by_length)==0
    # Even fixed masks of unequal sizes require weighting for calibration.
    assert (Q(3,3)+Q(-1,1))/2 == 0 and Q(3-1,8) == Q(1,4)
    # On the real flat schedule 0011 repeats with a near-identical audit.
    f, cur, F, A, L = [], None, 0, 0, 0
    for t in range(65536):
        a = 0 if cur is None else f[cur]
        cur = t if cur is None else (cur-1 if cur else None)
        x = (t//2)%2
        f.append(x)
        F += x
        A += a
        L += x*a
    assert F == 32768 and 32740 <= L <= A <= 32768
    print("Adaptive A-normalization mean -1/4, B-normalization 0. Flat 0011 counts:",F,A,L)


def settle(w, cash, b, B, k, d):
    # h=1/2**b. k is a positive integer, fraction 2**(-k).
    # Per-tick stake fixed independently of d. d is the sum of signed hits.
    scale = 1 << b
    stake = w//(B << k)
    shadow = w+divup(w*d, B << k)
    physical = cash + stake*d
    gap = shadow - (w + stake*d)
    # On a loss, the rounded-down unit stake can leave extra cash.
    assert -B < gap <= B and B*stake <= w <= cash
    draw = max(0,shadow-scale,physical-2*scale)
    w_next = min(scale,shadow)
    a_next = physical-draw
    assert a_next + draw == physical
    assert a_next-w_next >= min(scale, cash-w-B)
    assert 0 < w_next <= a_next <= 2*scale
    if d == 0:
        assert (w_next,a_next,draw,gap)==(w,cash,0,0)
    return w_next,a_next,draw


def wallet():
    # Two interleaved accounts. Settle each lane before it is reused.
    # Toy block widths here exercise rounding, independent of the cost test.
    lanes = [(1,2,0,Q(0),Q(0),Q(1),Q(0))]*2
    index = 0
    for j in range(3,16):
        b = width(j)
        B = 1 << (j//2)
        for i in range((1 << j)//B):
            lane = index % 2
            w,a,old,used,paid,ideal,ideal_paid = lanes[lane]
            w <<= b-old
            a <<= b-old
            d = (0,-B,B//2,B)[index%4] if j<7 else B//2
            w,a,draw = settle(w,a,b,B,2,d)
            used += Q(B,1<<b)
            paid += Q(draw,1<<b)
            G = ideal*(1+Q(d,4*B))
            ideal = min(Q(1),G)
            ideal_paid += max(0,G-1)
            assert Q(a-w,1<<b) >= 1-used and used <= Q(1,2)
            assert paid >= ideal_paid and Q(w,1<<b) >= ideal
            lanes[lane] = w,a,b,used,paid,ideal,ideal_paid
            index += 1
    assert min(x[4] for x in lanes)>1
    for b in range(3,10):
        for w in range(1,1+(1<<b)):
            for B in (1,2,4,8,16):
                for d in range(-B,B+1):
                    settle(w,w+(1<<b),b,B,2,d)
    print("Funded two-lane integer settlement:",index,"blocks and all small signed counts.")


def reduction(rows):
    # A finite front end sums each group of 64 input pairs into 3 words.
    groups = []
    for start in range(0,len(rows),64):
        group = rows[start:start+64]
        groups.append((sum(x for x,a in group),sum(a for x,a in group),
                       sum(a*x for x,a in group)))
    width_in, work = 7, 0
    while len(groups)>1:
        out = []
        for x,y in zip(groups[::2],groups[1::2]):
            sums = []
            for l,r in zip(x,y):
                value = carry = 0
                for bit in range(width_in+1):
                    v = ((l>>bit)&1) + ((r>>bit)&1) + carry
                    value |= (v&1)<<bit
                    carry = v>>1
                    work += 1
                assert not carry and value == l+r
                sums.append(value)
            out.append(tuple(sums))
        groups = out
        width_in += 1
    return groups[0],work


def serial():
    B = 1 << 18
    rows = [(int(i%7<3),int(i%13<8)) for i in range(B)]
    sums,work = reduction(rows)
    assert sums == (sum(x for x,a in rows),sum(a for x,a in rows),sum(a*x for x,a in rows))
    assert work <= 27*B//64
    for j in range(20,1025):
        b = width(j)
        size = 1 << (256*(b+1)**2-1).bit_length()
        assert size <= 1<<j and (1<<j)%size == 0
        assert 27*size//64+64*(b+1)**2 < size
        # Even the maximum unit gross gain cannot cover this per-input fee.
        assert Q(size,65536) > 1
    print("Three counters:",work,"full-adder steps for",B,"ticks. Capacity inequalities j=20..1024.")


def weights():
    # Scales 1 and sqrt(2). Normalize by reciprocal scale in the proof.
    p,q = 54608393,38613965
    assert p*p-2*q*q == -1
    assert 2*q*q < (p+1)**2
    assert p-q != 0
    # Stage weights lambda_i=2^(-i)/scale_i leave dyadic tick multiples.
    for x,y in product(range(-20,21), repeat=2):
        z = Q(x,2)-Q(y,4)
        assert z == 0 or abs(z) >= Q(1,4)
    print("Fixed heterogeneous scales cancel under reciprocal weighting.")


if __name__ == "__main__":
    reserve()
    gates()
    wallet()
    serial()
    weights()
