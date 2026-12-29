"""Independent finite example for ClearComplete. Only the Python standard library is used."""
from itertools import product

def neighbors(p):
    x, y = p
    return {(x-1,y), (x+1,y), (x,y-1), (x,y+1)}

def connected(D):
    front = [min(D)]
    visited = set(front)
    for p in front:
        for q in sorted(neighbors(p) & D - visited):
            visited.add(q)
            front.append(q)
    return visited == D

def box(p):
    x,y = p
    return {(x+i,y+j) for i,j in product((-1,0,1),repeat=2)}

def check(n):
    centers = {(i,i) for i in range(n)} | {(n+i,n-1+i) for i in range(n)}
    D = set().union(*(box(p) for p in centers))
    parity = lambda p: 1 if sum(p)%2 == 0 else -1
    assert len(D)==10*n+2 and sum(map(parity,D))==0 and connected(D)
    assert max(len(neighbors(p)&D) for p in D) == 4
    edges = [(p,q) for p in D for q in neighbors(p)&D if p<q]
    assert all(connected(D-{p,q}) for p,q in edges)
    frame = set(product(range(-2,2*n+2), repeat=2))
    assert connected(frame-D)
    for x,y in frame:
        cells = {(x+i,y+j) for i,j in product((0,1),repeat=2)} & D
        if len(cells)==2:
            assert neighbors(min(cells)) & cells
    W = {p for p in D if box(p)<=D}
    assert (0,0) in W and (1,1) in W and not W & {(0,1),(1,0)}
    L = {p for p in D if p[0]<n}
    cut = [(p,q) for p,q in edges if p in L and q not in L]
    excess = sum(map(parity,L))
    outlets = sum(parity(p)==1 for p,q in cut)
    assert excess==n-1 and outlets==1 and excess>outlets
    print(f'n={n} cells={len(D)} edges_checked={len(edges)} centers={len(W)} even_excess={excess} even_outlets={outlets}')
    if n==3:
        print('cut',sorted(cut))
        for y in reversed(range(-1,2*n)):
            print(''.join('#' if (x,y) in D else '.' for x in range(-1,2*n+1)))

for n in range(3,13):
    check(n)
