"""Rebuild the four-prime sieve, using only integer arithmetic."""
from itertools import combinations
from math import gcd, prod

L = 360360
PRIMES = (17, 19, 23, 29)
Q = prod(PRIMES)


def divisors(d):
    out = [1]
    for p in (2, 3, 5, 7, 11, 13) + PRIMES:
        old = out[:]
        while d % p == 0:
            d //= p
            out += [p*x for x in old]
            old = [p*x for x in old]
    if d != 1:
        raise ValueError("unexpected factor")
    return out


def sieve():
    live = set(range(Q))
    rules = []
    bound = 2*len(divisors(L*Q))-2
    for s in range(1, bound):
        a = gcd(L, s)
        t = 2*len(divisors(a))
        b = 0
        while t <= s+2:
            t *= 2
            b += 1
        for subset in combinations(PRIMES, b):
            h = prod(subset)
            hit = live.intersection(range(s % h, Q, h))
            if not hit:
                continue
            d = a*h
            ds = divisors(d)
            if 2*len(ds) <= s+2 or any((s+d*u) % L == 0 for u in ds):
                raise ArithmeticError((s, h, d))
            rules.append((s, h, d, len(ds), len(hit)))
            live.difference_update(hit)
    return live, rules


if __name__ == "__main__":
    live, rules = sieve()
    print("s,h,d,tau_d,newly_excluded")
    for rule in rules:
        print(*rule, sep=",")
    print("survivors:", len(live), "rules:", len(rules),
          "exception checks:", sum(r[3] for r in rules))
