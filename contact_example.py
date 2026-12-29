"""Why a condition on contacts with the hub need not extend to a larger patch."""
from classify_disk import classify, components, neighbours
D = {(-1,-2),(-1,-1),(-1,0),(0,-2),(0,-1),(0,0),(0,1),(0,2),
     (1,-2),(1,-1),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0),(3,1),(4,0)}
hub = {(0,0),(1,0),(0,1),(1,1)}
patch = hub | {(0,-1),(1,-1),(2,0),(2,1),(0,2),(1,2)}
def contacts(K):
    return [sorted(K & set().union(*(neighbours(x) for x in C))) for C in components(D-K)]
print(len(D), classify(sorted(D)))
print("Square", contacts(hub))
print("Patch", contacts(patch))
assert max(map(len,contacts(hub))) <= 2
assert max(map(len,contacts(patch))) == 3
