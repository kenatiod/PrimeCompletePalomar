#!/usr/bin/env python3
"""Independent finite-range audit, not a Lean proof or formal dependency.

For each positive k <= LIMIT, compute the distinct prime divisors of
k and k+1 by exact integer division using a smallest-prime-factor sieve.
A nonempty support is an initial prime segment iff its size equals
the rank (one-based) of its maximum prime.
"""
from math import isqrt

LIMIT = 633555
KNOWN = [
    1, 2, 3, 5, 8, 9, 14, 15, 20, 24, 35, 80, 125, 224, 384, 440,
    539, 714, 1715, 2079, 2400, 3024, 4374, 9800, 12375, 123200,
    194480, 633555,
]


def main():
    n = LIMIT + 1
    spf = list(range(n + 1))
    for p in range(2, isqrt(n) + 1):
        if spf[p] == p:
            for j in range(p * p, n + 1, p):
                if spf[j] == j:
                    spf[j] = p
    rank = {p: i for i, p in enumerate(
        (p for p in range(2, n + 1) if spf[p] == p), start=1
    )}

    def support(m):
        result = set()
        while m > 1:
            p = spf[m]
            result.add(p)
            while m % p == 0:
                m //= p
        return result

    previous = support(1)
    hits = []
    for k in range(1, LIMIT + 1):
        current = support(k + 1)
        primes = previous | current
        if primes and len(primes) == rank[max(primes)]:
            hits.append(k)
        previous = current
    if hits != KNOWN:
        raise SystemExit(f"Catalogue mismatch: {hits}")
    print(f"Checked {LIMIT} starts; exactly {len(hits)} known terms.")
    print(hits)


if __name__ == "__main__":
    main()
