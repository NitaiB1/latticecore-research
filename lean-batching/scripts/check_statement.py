"""Brute-force check (exact rationals) that the Lean statements are true.
Checks the statement, not the Lean proof. Run: python3 scripts/check_statement.py"""
from fractions import Fraction as F
def clog2(n): return (n-1).bit_length()
def cost(S,h,n): return F(S,n)+h*clog2(n)
bad=0; cases=0
for h in range(1,9):
  for S in range(0,600):
    for k in range(0,10):
      if 2**k*h < S <= 2**(k+1)*h:
        c=cost(S,h,2**k)
        for n in range(1,4097):
          cases+=1
          if c>cost(S,h,n): bad+=1
    if S<=2*h:
      for n in range(1,4097):
        cases+=1
        if cost(S,h,1)>cost(S,h,n): bad+=1
print(f"cases={cases} violations={bad}")
assert bad==0
