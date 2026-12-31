from itertools import product, combinations
m=32;c=16;d=5
F0=[tuple((1 if j==i else -c if j==i+1 else 0) for j in range(d)) for i in range(d-1)]
F=[tuple(k*x for x in f) for f in F0 for k in (1,2)]
G=[(k,0) for k in (1,3)]
T=(0,0,0,0,1);U=(1,0)
ann=tuple(c**(d-1-j) for j in range(d))
dot=lambda x,y:sum(a*b for a,b in zip(x,y))
assert max(map(abs,ann))==c**4>m**3
assert max(map(abs,ann))<=m**4
assert all(dot(ann,f)==0 for f in F) and dot(ann,T)==1
assert max(abs(v) for f in F for v in f)==m
# Every integral annihilator of the first dictionary is an integer multiple of ann;
# if it detects T, its first coordinate has magnitude at least c^4.
# Every detection of T below m^3 therefore detects at least one doubled chain row.
# G has two nonzero multiples of the target. Hence input demand 2 is valid.
D=[tuple(x*y for x in f for y in g) for f,g in product(F,G)]
assert len(set(D))==len(D)==16
L=tuple(1 if i==4 and j==0 else 0 for i in range(d) for j in range(2))
Tprod=tuple(x*y for x in T for y in U)
assert dot(L,Tprod)==1
hits=[i for i,f in enumerate(D) if dot(L,f)!=0]
assert len(hits)==4
assert all(any(dot(L,v)!=0 for i,v in enumerate(D) if i not in E) for E in combinations(range(len(D)),3))
assert all(dot(L,v)==0 for i,v in enumerate(D) if i not in hits)
# Stronger output guarantee for this example directly: Tprod detects iff column0 last
# coordinate nonzero; a bounded such column cannot satisfy every chain relation.
# All four tagged products of a detecting base row survive at least one after three erasures.
# Exhaust a small-height analogous test set, independent of Lean.
checks=0
for n in range(2,5):
 for c0 in (2,3,4):
  FF=[tuple(k*(1 if j==i else -c0 if j==i+1 else 0) for j in range(n)) for i in range(n-1) for k in (1,2)]
  for l in product(range(-2,3),repeat=n):
   if l[-1]==0 or max(map(abs,l))>=c0**(n-1):continue
   assert sum(dot(l,f)!=0 for f in FF)>=2
   checks+=1
print('m=32; primitive annihilator =',ann,'height=',max(map(abs,ann)))
print('m^3=',m**3,'m^4=',m**4,'strict applicability beyond 4/7')
print('16 distinct tensor offers; exact detecting count 4; three losses tolerated, four can fail')
print('small independent contraction controls:',checks)
from fractions import Fraction as Q
from itertools import product
# Two affordable tagged local terms of demand 1, one in each arithmetic place.
# Q at arch and 2-adic places with target 1; local decompositions 15/16+1/16
# and -15+16. Actual residual weights bounded by 1/10, cheap weights by 6/5.
base=Q(1,10); cheap=Q(6,5)
assert abs(Q(15,16))<=cheap and abs(Q(1,16))<=base
assert Q(1)<=cheap and Q(1,16)<=base # |-15|_2 and |16|_2
patterns=[(f,g,(base+cheap*f)*max(base,cheap*g)) for f,g in product((0,1),repeat=2) if f+g<=1]
worst=max(x[2] for x in patterns)
separate=(base+cheap)*cheap
assert worst==Q(13,100)<1 and separate==Q(39,25)>1
print('One shared erasure budget: exact worst joint residual product =',worst,'; separate local maxima product =',separate)
