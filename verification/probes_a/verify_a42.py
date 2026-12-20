"""A42. Exact small-matrix and fee controls. Requires NumPy."""
from fractions import Fraction as Q
from itertools import product, permutations
import numpy as np

I = np.eye(2, dtype=np.int64)
X = np.array([[0, 1], [1, 0]], dtype=np.int64)
Z = np.diag(np.array([1, -1], dtype=np.int64))
J = X @ Z
Y = 1j*J
tensor = np.kron


def eq(a, b):
    assert np.array_equal(a, b), (a, b)


def fees():
    # A predetermined clock rule, no future observations. Same totals as B43.
    wallet = Q(2)
    paid = Q(0)
    wins = 0
    for t in range(1000):
        x = int(t % 20 < 11)
        wins += x
        wallet -= Q(1,5)
        side = int(t % 20 < 11)
        assert wallet >= 1
        wallet += 1 if x == side else -1
        draw = max(0, wallet-2)
        paid += draw
        wallet -= draw
    assert wins == 550 and wallet == 2 and paid == 800
    # B43 B=16 at t=0 uses h=1/8. Every later start is in j>=4.
    assert Q(1,4)+Q(1,2)+16*Q(1,8)*Q(1,64) == Q(25,32) < 1
    print("Fee control: 550/1000, cap 2, fee 1/5, clock predictor withdraws 800.")


def parity():
    for t in product((-1,1), repeat=3):
        v = t[0]*t[1]*t[2]
        scores = [sum(x*y for x,y in zip(t,(a,b,-a*b)))
                  for a,b in product((-1,1), repeat=2)]
        assert max(scores) == 2-v
    print("All 32 sign cases checked. Best scores 3 and 1.")


def local_blindness():
    H = tensor(J,J)
    unit = tensor(I,I)
    eq(H.T,H)
    eq(H@H,unit)
    for a,b in product((I,X,Z), repeat=2):
        assert np.trace(tensor(a,b)@H) == 0
    # Two projectors of rank 2 after division by two.
    for s in (-1,1):
        P = unit+s*H
        eq(P@P,2*P)
        assert np.trace(P) == 4
        assert np.trace(H@P) == 4*s
    eq((unit+H)@(unit-H),np.zeros_like(unit))
    print("All nine local rebit products blind to J tensor J. Joint sectors orthogonal.")


def seq_num(a,b,c):
    # Four times the sequential Lueders triple moment operator.
    u = b@c+c@b
    return a@u+u@a


def sequence():
    for a,b,c in product((I,-I,X,Z,Y), repeat=3):
        combo = seq_num(a,b,c)+seq_num(c,a,b)-seq_num(b,a,c)
        eq(combo,2*(a@b@c+c@b@a))
    for a,b,c in permutations((X,Z,Y)):
        eq(seq_num(a,b,c),np.zeros_like(Y))
    # A shared classical sign can fool separate one-site calibration.
    anticorrelated = np.diag([0,1,1,0])/2
    assert np.trace(anticorrelated@tensor(Z,I)) == 0
    assert np.trace(anticorrelated@tensor(I,Z)) == 0
    assert np.trace(anticorrelated@tensor(Z,Z)) == -1
    assert -3*np.trace(anticorrelated@tensor(Z,Z)) == 3
    print("125 sequential operator identities checked. Pauli triple controls vanish.")


def network():
    # Bell eigenspace labels for X,X and Z,Z. All constants exactly dyadic.
    bell = {}
    for x,z in product((-1,1),repeat=2):
        P = (tensor(I,I)+x*tensor(X,X))@(tensor(I,I)+z*tensor(Z,Z)) / 4
        eq(P@P,P)
        assert np.trace(P) == 1
        bell[x,z] = P
    eq(sum(bell.values()),tensor(I,I))
    # Two normalized EPR pairs, order A,B1,B2,C.
    vec = np.array([1,0,0,1],dtype=np.int64)
    pure = tensor(vec,vec)
    rho = np.outer(pure,pure)/4
    real = (tensor(X,I),tensor(Z,I),tensor(J,J))
    for a in real:
        eq(a.T,a)
        eq(a@a,np.eye(4))
        eq(a@tensor(I,J),tensor(I,J)@a)
    for a,b in permutations(real,2):
        eq(a@b,-b@a)
    K = real[0]@real[1]@real[2]
    eq(K,-tensor(I,J))
    joint = [tensor(a,a) for a in real]
    H = tensor(K,K)
    for x,z in bell:
        P = bell[x,z]
        # Bob's projection and partial trace. rho_AC|b normalizes to P.
        op = tensor(tensor(I,P),I)
        post = (op@rho@op).reshape(2,4,2,2,4,2)
        sub = np.einsum("abcdbf->acdf",post).reshape(4,4)
        eq(sub,P/4)
        signs = (x,z,-x*z)
        for a,s in zip((X,Z,Y),signs):
            eq(tensor(a,a)@P,s*P)
        # A,C each get a data rebit and a flag rebit.
        for u in range(5):
            t = Q(u,4)
            flags = (4*tensor(I,I)-u*tensor(J,J))/16
            # Reorder data A,C and flags A,C to A-data,A-flag,C-data,C-flag.
            state = tensor(P,flags).reshape((2,)*8).transpose(
                0,2,1,3,4,6,5,7).reshape(16,16)
            corr = [np.trace(state@a) for a in joint]
            eq(corr,[x,z,-x*z*float(t)])
            score = sum(s*c for s,c in zip(signs,corr))
            assert score == 2+float(t) and np.trace(H@state) == -float(t)
            if t == 1:
                # Every nonzero local outcome remains in the same sector.
                for i,j in product(range(3),repeat=2):
                    a,b = real[i],real[j]
                    for left,right in product((-1,1),repeat=2):
                        R = tensor(np.eye(4)+left*a,np.eye(4)+right*b)/4
                        branch = R@state@R
                        goal = (1+left*right*signs[i]*(i==j))/4
                        assert np.trace(branch) == goal
                        eq(H@branch,-branch)
    print("Complex score 3. Real score 2+t at t=0,1/4,...,1 for every Bob label.")
    print("144 conditional real branches preserve the perfect orientation sector.")


def angular():
    # Three planar real reflections with rational coordinates. Bell swapping
    # yields signs x,z on the two basis axes. Products of three such
    # reflections are traceless, hence q=0 on the maximally mixed product.
    axes = [(5,0),(0,5),(3,4),(3,-4),(-3,4),(-3,-4)]
    for x,z in axes:
        R = x*X+z*Z
        eq(R@R,25*I)
    labels = [(x,z,-x*z) for x,z in product((-1,1), repeat=2)]
    best = Q(0)
    for triple in product(axes, repeat=3):
        a,b,c = [x*X+z*Z for x,z in triple]
        assert np.trace(a@b@c)==0
        # Same axes on both ends. Optimize each reported label separately.
        total = 0
        for x,z,_ in labels:
            vals = [x*u*u+z*v*v for u,v in triple]
            total += max(sum(s*t for s,t in zip(label,vals)) for label in labels)
        S = Q(total,100)
        assert S < Q(3,2) or 4*S**3-27*S <= 0
        best = max(best,S)
    v = Q(29,30)
    assert 4*v**3-3*v-Q(1,10) == Q(4139,6750)
    print("216 exact planar axis controls, maximum sampled score",best)


if __name__ == "__main__":
    fees()
    parity()
    local_blindness()
    sequence()
    network()
    angular()
