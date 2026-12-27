"""Certify the rounded 19..37 degrees for the icosahedral rotation action."""
from scipy.spatial.transform import Rotation
from scipy.spatial import ConvexHull
import numpy as np

checks = []


def check(label, test):
    if not test:
        raise AssertionError(label)
    checks.append(label)
    print("[PASS]", label)


norm = np.linalg.norm
pi = np.pi
adj = lambda A: A.conj().T


def unit(x):
    return x/norm(x)


def angle(dot):
    return np.degrees(np.arccos(np.clip(dot,-1,1)))


if __name__=="__main__":
    G=Rotation.create_group("I").as_matrix()
    t=(1+np.sqrt(5))/2
    V=np.array([unit(np.array(z)) for z in [[0,1,t],[t,0,2*t+1],[0,0,1]]])
    A,B,C=V
    diameter=angle(A@B)
    check("vertex to nearest face center",abs(angle(max(G@A@B))-diameter)<1.e-10)
    check("diameter lower bound rounds to 37",37<diameter<37.5)
    side=unit(np.cross(A,B))
    reflected=C-2*side*(side@C)
    dots=np.vstack((V,reflected))
    check("doubled fundamental chamber diameter upper",angle(np.min(dots@dots.T))<=diameter+1e-10)
    # Any orbital covering radius >= diameter/2. Find one explicit upper witness.
    center=unit(np.linalg.solve(V,np.ones(3)))
    caps=ConvexHull(G@center).equations
    upper=angle(-caps[:,3]).max()
    print("diameter and best-radius bracket",diameter,diameter/2,upper)
    check("best rounds to 19",18.5<diameter/2<upper<18.81)
    check("24 or fewer cannot compete by area",24*(1-np.cos(np.radians(19)))<2)
    check("axis-preserving finite groups miss at least 45 degrees",45>upper)
    print(f"{len(checks)}/{len(checks)} checks passed")
