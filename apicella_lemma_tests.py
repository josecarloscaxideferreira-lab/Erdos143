"""Exhaustive small-parameter tests of two lemmas of the Apicella construction.

Lemma cost:  p >= 2D, q = p-1, c = p/q, r = floor(q/D), B = {z mod p : |z| <= r}.
             If l mod p not in B then |c*D*h - D*l| > 1 for every integer h.
             Also |B|/p <= 3/D.
Lemma grid:  a = H*N/q (q = H*G-1 ... any q = p-1 with p = H*G), D = t*N, H not | D.
             Then |k*a - D*l| = (a/H) * |k*H - t*q*l| for all integers k, l.
"""
from fractions import Fraction
import random

def lemma_cost(D, p, lmax, hmax):
    q = p - 1
    r = q // D
    B = {z % p for z in range(-r, r + 1)}
    bad = 0
    tested = 0
    for l in range(1, lmax + 1):
        if l % p in B:
            continue
        for h in range(-hmax, hmax + 1):
            # |c D h - D l| = D |p h - q l| / q   (exact, as a Fraction)
            val = Fraction(D * abs(p * h - q * l), q)
            tested += 1
            if val <= 1:
                bad += 1
    dens_ok = Fraction(len(B), p) <= Fraction(3, D)
    return tested, bad, dens_ok

tot_t = tot_b = 0
dens_all = True
for D in (48, 49, 60, 97, 120):
    for p in list(range(2 * D, 2 * D + 40)) + [3 * D + 1, 5 * D + 7, 1009, 2003]:
        if p < 2 * D:
            continue
        t, b, d = lemma_cost(D, p, lmax=600, hmax=700)
        tot_t += t
        tot_b += b
        dens_all &= d
print("Lemma cost:  tested %d (l,h) pairs, violations %d, density bound |B|/p<=3/D holds for all: %s"
      % (tot_t, tot_b, dens_all))

# Lemma grid identity
random.seed(5)
bad = 0
n = 0
for _ in range(20000):
    H = random.choice([3, 5, 7, 11, 13, 101, 1009])
    G = random.choice([2, 3, 4, 5, 6, 8, 9, 10, 11, 12])
    p = H * G
    q = p - 1
    N = random.randint(1, 400)
    t = random.randint(1, 60)
    D = t * N
    if D % H == 0:
        continue
    a = Fraction(H * N, q)
    k = random.randint(-300, 300)
    l = random.randint(-300, 300)
    lhs = abs(k * a - D * l)
    rhs = (a / H) * abs(k * H - t * q * l)
    n += 1
    if lhs != rhs:
        bad += 1
print("Lemma grid identity: tested %d random instances, mismatches %d" % (n, bad))
