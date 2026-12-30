"""Independent verification by scanning divisors instead of shifts. Python 3.9+."""
from math import gcd, isqrt
from sieve import sieve

L, Q = 360360, 215441


def ds(x):
    return {v for t in range(1, isqrt(x)+1) if x % t == 0 for v in (t, x//t)}


def require(test, *context):
    if not test:
        raise ValueError(context)


def base():
    # Inductively force A*p | n by eliminating n = A*i (mod A*p), 0 < i < p.
    A = 1
    exceptions = []
    for p in [2, 3, 2, 5, 2, 3, 7, 11, 13]:
        for i in range(1, p):
            r = A*i
            s = next(j for j in range(1, 25) if 2*len(ds(gcd(A*p, r-j))) > j+2)
            d = gcd(A*p, r-s)
            for u in sorted(ds(d)):
                n = s+d*u
                if n > 24 and n % (A*p) == r:
                    require(len(ds(n-s)) > s+2, n, s)
                    exceptions.append((n, s, len(ds(n-s))))
        A *= p
    require(A == L)
    return sorted(exceptions)


def verify():
    expected, rules = sieve()
    require(gcd(L, Q) == 1)
    # Check the individual witnesses, including all possible small cofactors.
    remaining = set(range(Q))
    tests = 0
    for s,h,d,t,count in rules:
        require(0 < s < L and Q % h == 0 and gcd(h, L) == 1 and d == h*gcd(s,L))
        divs = ds(d)
        require(len(divs) == t and 2*t > s+2)
        require(all((s+d*u) % L != 0 for u in divs), s,h,d)
        tests += len(divs)
        dead = {r for r in remaining if (r-s) % h == 0}
        require(len(dead) == count, s,h)
        remaining -= dead
    # All possible d | LQ, even those smaller than gcd(n-s,LQ).
    other = set(range(Q))
    for d in ds(L*Q):
        a,h = gcd(d,L),gcd(d,Q)
        require(d == a*h)
        for s in range(a, 2*len(ds(d))-2, a):
            other.difference_update(range(s % h, Q, h))
    require(other == remaining == expected and len(other) == 4374)
    require(len(rules) == 117 and tests == 2568)
    print("Base exceptions (n, shift, tau):", base())
    print("PASS:", len(rules), "rows,", tests, "cofactor checks,",
          Q-len(other), "excluded,", len(other), "remaining")


if __name__ == "__main__":
    verify()
