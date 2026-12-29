"""Exercise the finite classifier on small disks up to lattice isometry."""
from collections import Counter
from classify_disk import classify, neighbours
from itertools import product
import sys


def canonical(sites):
    def translate(L):
        x0 = min(x for x,y in L)
        y0 = min(y for x,y in L)
        return tuple(sorted((x-x0,y-y0) for x,y in L))
    return min(translate([(i*p[s],j*p[1-s]) for p in sites])
               for i,j,s in product((-1,1),(-1,1),(0,1)))


def eligible(sites):
    D = set(sites)
    if sum((-1)**(x+y) for x,y in D):
        return False
    corners = Counter((x+i,y+j) for x,y in D for i,j in product((0,1),repeat=2))
    if len(corners)-3*len(D)+sum(len(neighbours(p)&D) for p in D)//2 != 1:
        return False
    for (x,y),count in corners.items():
        if count == 2 and ((x,y) in D) == ((x-1,y-1) in D):
            return False
    return True


def run(limit):
    shapes = {((0,0),)}
    for n in range(2,limit+1):
        new = set()
        for S in shapes:
            border = set().union(*(neighbours(x) for x in S))-set(S)
            for x in border:
                T = S+(x,)
                if n == limit and not eligible(T):
                    continue
                new.add(canonical(T))
        shapes = new
        if n % 2 == 0:
            count = Counter(classify(T).get("reason","isomorphism") for T in shapes if eligible(T))
            print(n, sum(count.values()), dict(sorted(count.items())), flush=True)


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv)>1 else 10)
