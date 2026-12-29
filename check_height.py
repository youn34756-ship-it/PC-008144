"""Independent voxel-level cross-check of the row formula on small cylinders."""
from itertools import combinations
from collections import Counter

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

def tilings(region):
    if not region:
        yield ()
        return
    x=min(region)
    for d in ((1,0,0),(0,1,0),(0,0,1)):
        y=add(x,d)
        if y in region:
            tile=(x,y) if sum(x)%2==0 else (y,x)
            for rest in tilings(region-{x,y}):
                yield (tile,)+rest

def check(board,height):
    voxels={(x,y,z) for x,y in board for z in range(height)}
    turns=Counter()
    measures={}
    for tiles in tilings(voxels):
        steps=sorted((a[2],a[:2],b[:2]) for a,b in tiles if a[2]==b[2])
        raw=0
        for (k,a,b),(j,c,d) in combinations(steps,2):
            if j>k and {a,b}&{c,d}:
                raw+=(d[0]-c[0])*(b[1]-a[1])-(d[1]-c[1])*(b[0]-a[0])
        initial={p for p in board if sum(p)%2==0}
        occ=set(initial)
        field=0
        for k,a,b in steps:
            assert a in occ and b not in occ and (sum(a)+k)%2==0
            if a[0]==b[0]:
                def charge(S):
                    return (b[1]-a[1])*sum((x>a[0])-(x<a[0]) for x,y in S if y in (a[1],b[1]))
                field+=charge(initial)-charge(occ)
            occ.remove(a)
            occ.add(b)
        assert occ==initial and raw==2*field and raw%4==0
        turns[raw//4]+=1
        measures[frozenset(frozenset(tile) for tile in tiles)]=raw
    flips=0
    for tiles,g in measures.items():
        for e,f in combinations(tiles,2):
            a,b=sorted(e)
            c,d=sorted(f)
            if tuple(y-x for x,y in zip(a,b))!=tuple(y-x for x,y in zip(c,d)):continue
            if sum(abs(i-j) for i,j in zip(a,c))!=1:continue
            other=tiles-{e,f}|{frozenset((a,c)),frozenset((b,d))}
            assert other!=tiles and measures[other]==g
            flips+=1
    assert flips%2==0
    print(len(board),height,len(measures),flips//2,sorted(turns.items()))

if __name__=='__main__':
    rect=lambda x,y:{(a,b) for a in range(x) for b in range(y)}
    for board,height in [(rect(2,3),4),(rect(3,4),2),(rect(3,3)-{(0,0)},2),
                         (rect(3,3)|{(3,2)},2),({(0,0),(1,0),(2,0),(0,1),(0,2),(-1,0)},4)]:
        assert sum((-1)**sum(p) for p in board)==0
        check(board,height)
