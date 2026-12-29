"""Finite graph tests in PC8144.lean. Python 3.10+, no external dependencies.
Input: a JSON list of the integer centre coordinates, one pair per site.
The caller supplies a disk. We check the graph hypotheses used by the theorem.
"""
from itertools import product
import json
import sys


def neighbours(v):
    x, y = v
    return {(x+1, y), (x-1, y), (x, y+1), (x, y-1)}


def components(vertices):
    pending = set(vertices)
    while pending:
        seed = min(pending)
        queue = [seed]
        pending.remove(seed)
        for x in queue:
            for y in sorted(neighbours(x) & pending):
                pending.remove(y)
                queue.append(y)
        yield set(queue)


def faces(D):
    for x, y in sorted(D):
        ring = [(x, y), (x+1, y), (x+1, y+1), (x, y+1)]
        if set(ring) <= D:
            yield ring


def oriented(ring):
    for seq in (ring, ring[::-1]):
        for i in range(4):
            yield seq[i:] + seq[:i]


def direction(e, step):
    return int(step == e) - int(step == e[::-1])


def pair_tests(square, e, f, all_faces):
    # For noncentral flips, every nonzero curl gives two membership clauses.
    tests = []
    for ring in all_faces:
        if not (set(e) <= set(ring) or set(f) <= set(ring)):
            continue
        for a, b, c, d in oriented(ring):
            def curl(t):
                return (direction(t, (a,b)) + direction(t, (c,d))
                        - direction(t, (a,d)) - direction(t, (c,b)))
            if set(ring) == square and curl(e) + curl(f) == 0:
                continue
            for side, edge in enumerate((e, f)):
                if curl(edge):
                    tests.append((side, {a, c}, {b, d}))
    return tests


def twins(D, k, all_faces):
    if k < 4:
        return
    for ring in all_faces:
        square = set(ring)
        blocks = list(components(D - square))
        gates = [square.intersection(set().union(*(neighbours(x) for x in B))) for B in blocks]
        for a, b, c, d in oriented(ring):
            e = a, b
            for i, j, _, _ in oriented(ring):
                f = i, j
                labels = [[t for t, edge in enumerate((e, f)) if G <= set(edge)] for G in gates]
                if not all(labels):
                    continue
                tests = pair_tests(square, e, f, all_faces)
                for assignment in product(*labels):
                    A = set().union(*(B for B, t in zip(blocks, assignment) if t == 0))
                    if len(A) != k - 2:
                        continue
                    C = D - square - A
                    if all((p & (A, C)[t]) and (q & (A, C)[t]) for t, p, q in tests):
                        yield dict(face=[a,b,c,d], e=e, f=f, A=sorted(A), C=sorted(C))


def classify(sites):
    D = set(sites)
    if not D or len(D) != len(sites) or any(len(p) != 2 or any(type(i) != int for i in p) for p in D):
        raise ValueError("Expected distinct integer sites on a nonempty board")
    if 2*sum(sum(x) % 2 for x in D) != len(D) or len(list(components(D))) != 1:
        raise ValueError("The board must be connected and balanced")
    axes = [range(min(u)-1, max(u)+2) for u in zip(*D)]
    if len(list(components(set(product(*axes)) - D))) != 1:
        raise ValueError("The missing sites must be edge-connected")
    k = len(D)//2
    if max(len(neighbours(x) & D) for x in D) < 3:
        return dict(isomorphism=False, reason="degree")
    for x in sorted(D):
        if len(list(components(D - {x}))) >= 3:
            return dict(isomorphism=False, reason="fork", cut=x)
    all_faces = list(faces(D))
    for x in sorted(D):
        for y in sorted(neighbours(x) & D):
            if x >= y:
                continue
            ends = {x, y}
            opposite = set().union(*(set(F)-ends for F in all_faces if ends <= set(F)))
            if opposite:
                sizes = [len(C) for C in components(D-ends) if C & opposite]
                if max(sizes) < k:
                    return dict(isomorphism=False, reason="neck", edge=[x,y], visible=sizes)
    twin = next(twins(D, k, all_faces), None)
    if twin:
        return dict(isomorphism=False, reason="twin", **twin)
    return dict(isomorphism=True)


if __name__ == "__main__":
    if len(sys.argv) == 2:
        with open(sys.argv[1], encoding="utf-8") as stream:
            print(json.dumps(classify([tuple(v) for v in json.load(stream)])))
    else:
        for w, h in [(1,4), (2,3), (2,4), (3,4), (4,4)]:
            print(f"{w} x {h}", json.dumps(classify(list(product(range(w),range(h))))))
