"""A40. Exact integer wallets, shadow failure, sweep schedules and finite stages."""
from fractions import Fraction as Q
from itertools import product


def down_control():
    # B41 part 2(b) with the same physical wallet and a different word.
    shadow = ideal = Q(1)
    wallet = Q(3)
    paid = ideal_paid = Q(0)
    bankrupt = recovered = None
    for t, bit in enumerate([0]*42+[1]*256):
        j = (t+2).bit_length()-1
        h = Q(1, 4**j)
        m = Q(9 if bit else 7, 8)
        stake = ((shadow/8)//h)*h
        gross = shadow*m
        shadow = (min(1, gross)//(h/2))*(h/2)
        take = (max(0, gross-1)//h)*h
        cash = wallet + (stake if bit else -stake)
        take += (max(0, cash-take-3)//h)*h
        wallet = cash-take
        paid += take
        ideal_paid += max(0, ideal*m-1)
        ideal = min(1, ideal*m)
        if not shadow and bankrupt is None:
            bankrupt = t+1
        if bit and ideal == 1 and recovered is None:
            recovered = t+1
    assert (bankrupt, recovered) == (42, 90)
    assert wallet > 0 and shadow == paid == 0 and ideal_paid > 26
    print("B41 floor: zero at 42, positive cash stranded, exact shadow recovers at 90.")


def width(j, mode):
    return 2*j if mode == "quad" else j + 2*j.bit_length()


def ceiling(word, mode, k=3, check=True):
    # Core state (w,a) in units of 1/D. Paid, ideal and budget are test
    # instruments. The running wallet needs none of them.
    w, a, D = 1, 2, 1
    paid = ideal_paid = used = Q(0)
    ideal = Q(1)
    peak_bits = 0
    for t, bit in enumerate(word):
        j = (t+2).bit_length()-1
        new = 1 << width(j, mode)
        scale = new//D
        w, a, D = w*scale, a*scale, new
        old = a
        stake, rem = divmod(w, 1 << k)
        assert 0 <= stake < w <= D and w <= a <= 2*D
        move = stake if bit else -stake
        gross = w + move + int(bit and rem != 0)
        w = min(D, gross)
        draw = max(gross-w, a+move-2*D)
        a += move-draw
        assert a+draw == old+move and 0 < w <= a <= 2*D and draw >= 0
        assert w.bit_length()+a.bit_length() <= 2*width(j, mode)+3
        peak_bits = max(peak_bits, w.bit_length()+a.bit_length())
        paid += Q(draw,D)
        if check:
            used += Q(1,D)
            g = ideal*(1+Q(1 if bit else -1, 1 << k))
            ideal_paid += max(0, g-1)
            ideal = min(1, g)
            assert used <= 1 and Q(a-w,D) >= 1-used
            assert Q(w,D) >= ideal and paid >= ideal_paid
    return paid, peak_bits


def positive():
    for mode in ("quad", "near"):
        for word in product(range(2), repeat=9):
            for k in (1, 3):
                ceiling(word, mode, k)
        take, bits = ceiling([0]*42+[1]*256, mode)
        assert take > 26
        take2, bits2 = ceiling([0]*4096+[1]*8192, mode, check=False)
        assert take2 > 900
        print(mode, "1024 short cases, payouts after 42/256 and 4096/8192:",
              float(take), float(take2), "peak persistent balance bits:", bits, bits2)


def schedules():
    # j from 2^(k-1) through 2^k-1 has k-bit index. The near schedule
    # charges 4^-k per sweep. Using only k extra bits charges 2^-k.
    near = critical = Q(0)
    for k in range(1, 65):
        first, last = 1 << (k-1), (1 << k)-1
        assert width(first,"near")-first == width(last,"near")-last == 2*k
        near += Q(last-first+1,4**k)
        critical += Q(last-first+1,2**k)
        assert near == (1-Q(1,2**k))/2 and critical == Q(k,2)
    sizes = [width(j,"near") for j in range(1,4097)]
    assert {b-a for a,b in zip(sizes,sizes[1:])} == {1,3}
    print("64 groups: near reserve < 1/2, critical reserve = 32, max extra bits per register/reset = 3.")


def negative():
    # Finite dyadic mixture, charging one grid tick on each departure from
    # the requested default. Test preference changes and weighted budgets.
    wallets = [1]*6
    draws = [0]*6
    weights = [32,16,8,4,2,1]
    D = 1
    t = F = L = 0
    tape, cur, snapshots = [], None, []
    for j in range(1,17):
        D *= 2
        wallets = [2*x for x in wallets]
        draws = [2*x for x in draws]
        count = min(6, 1+(j-1)//2)
        preferred = (j//4)%2
        charge = 0
        start = sum(w*x for w,x in zip(weights[:count],wallets))
        for _ in range(2**j):
            audit = 0 if cur is None else tape[cur]
            cur = t if cur is None else (cur-1 if cur else None)
            plans = [-1, 1, -audit, audit, 1 if t%2 else -1, -1 if t%3 else 1]
            stakes = [side if x else 0 for x,side in zip(wallets,plans)]
            net = sum(w*s for w,s in zip(weights[:count], stakes))
            bit = preferred if not net else int(net < 0)
            if bit != preferred:
                assert abs(net) >= 1
                charge += 1
            for i,s in enumerate(stakes):
                wallets[i] += (2*bit-1)*s
                draws[i] += max(0, wallets[i]-D)
                wallets[i] = min(wallets[i],D)
                assert 0 <= wallets[i] <= D
            F += bit
            L += bit*audit
            tape.append(bit)
            t += 1
        assert charge + sum(w*x for w,x in zip(weights[:count],wallets)) <= start
        if j in (7,11,15):
            snapshots.append((t,F,L))
    print("Finite harmonic control (rounds, fresh, lamp):", snapshots)


if __name__ == "__main__":
    down_control()
    schedules()
    positive()
    negative()
