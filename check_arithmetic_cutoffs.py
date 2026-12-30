"""Exact integer witnesses showing strict applicability of new cutoffs.
The annihilator of f_i=e_i-m e_{i+1} is the integer line
z=k(m^{n-1},...,m,1). No enumeration or floating-point inference is used.
"""
from fractions import Fraction
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def witness(m,n):
    F=[tuple(int(j==i)-m*int(j==i+1) for j in range(n)) for i in range(n-1)]
    z=tuple(m**(n-1-i) for i in range(n))
    T=tuple(int(j==n-1) for j in range(n))
    assert all(dot(z,f)==0 for f in F) and z[-1]==1 and dot(z,T)==1
    # Any integer annihilator is a multiple of z, by the recurrence.
    assert z[0]==m**(n-1)
    U=(1,0)
    D=[tuple(a*b for a in f for b in U) for f in F]
    output=tuple(a*b for a in T for b in U)
    short_nonzero=tuple(int(i==1) for i in range(2*n))
    assert all(dot(short_nonzero,d)==0 for d in D)
    assert dot(short_nonzero,output)==0
    # Every bounded annihilator of D (not merely this one) has first column
    # zero: the first column must be k*z; if |z_0|>m then k=0.
    assert z[0]>m
    # Tensor output not in the exact span: z in its first column separates.
    large=tuple(a*b for a in z for b in U)
    assert all(dot(large,d)==0 for d in D) and dot(large,output)==1
    return {'m':m,'n':n,'dictionary_size':n-1,'primitive_annihilator_height':z[0],
      'passes_height_m4':z[0]>m**4,'passes_height_m10':z[0]>m**10,
      'passes_height_m70':z[0]>m**70,'nonzero_bounded_output_test':True,
      'output_in_exact_span':False,
      'dictionary_entry_bound':max(abs(a) for f in F for a in f)}
a=witness(16,7); b=witness(16,16)
assert a['passes_height_m4'] and not a['passes_height_m10']
assert b['passes_height_m10'] and not b['passes_height_m70']
print(a); print(b)
print("Both tensor examples have a nontrivial output test family and targets outside the exact span.")
