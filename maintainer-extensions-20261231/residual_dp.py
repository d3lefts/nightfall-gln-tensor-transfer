"""Exact rational certificate computation for the joint erasure budget.
No network, floating points, or solvers. Each (q, w) is an affordable term.
"""
from fractions import Fraction as Q
from itertools import combinations, product
import random

def local_curve(arch: bool, base: Q, offers: list[tuple[int,Q]], budget: int) -> list[Q]:
    assert budget >= 0 and base >= 0 and all(q >= 0 and w >= 0 for q,w in offers)
    if not arch:
        return [max([base]+[w for q,w in offers if q <= k]) for k in range(budget+1)]
    table=[base]*(budget+1)
    for q,w in offers:
        if q <= budget:
            # Copy old table: includes q=0 without allowing repeated use of a tag.
            old=table[:]
            for k in range(q,budget+1):
                table[k]=max(old[k],old[k-q]+w)
    return table

def worst_product(places, budget):
    curve=[Q(1)]*(budget+1)
    for p in places:
        local=local_curve(*p,budget)
        curve=[max(curve[k-h]*local[h] for h in range(k+1)) for k in range(budget+1)]
    return curve

def brute(places,budget):
    options=[]
    for arch,base,offers in places:
        vals=[]
        for flags in product((0,1),repeat=len(offers)):
            selected=[(q,w) for (q,w),flag in zip(offers,flags) if flag]
            spend=sum(q for q,w in selected)
            residual=base+sum((w for q,w in selected),Q(0)) if arch else max([base]+[w for q,w in selected])
            vals.append((spend,residual))
        options.append(vals)
    answer=Q(0)
    for choice in product(*options):
        if sum(x[0] for x in choice)<=budget:
            mass=Q(1)
            for _,x in choice: mass*=x
            answer=max(answer,mass)
    return answer

if __name__=='__main__':
    rng=random.Random(20261230)
    cases=0
    for _ in range(300):
        places=[]
        for _ in range(rng.randrange(1,4)):
            places.append((bool(rng.randrange(2)),Q(rng.randrange(6),5),[(rng.randrange(5),Q(rng.randrange(12),7)) for _ in range(rng.randrange(5))]))
        budget=rng.randrange(9)
        curve=worst_product(places,budget)
        assert all(curve[k]==brute(places,k) for k in range(budget+1))
        cases+=budget+1
    fixed=[(True,Q(1,10),[(1,Q(6,5))]),(False,Q(1,10),[(1,Q(6,5))])]
    print('Exact DP matches exhaustive enumeration:',cases,'budget checks, zero mismatches')
    print('Two-place example budget curve:',worst_product(fixed,2))
