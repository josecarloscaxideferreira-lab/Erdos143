"""Exact test of the combinatorial device in Apicella's construction (Erdos #143 candidate).

Points are stored as unreduced pairs (num, den) of Python ints.
a_{i,n} = c_i * D * n = p*D*n / q,  p = H*G, q = p-1  (private prime H, auxiliary G).
Weight (analytic selection of heavy primitive label sets) is NOT tested here.
"""
import sys, time, random
from math import gcd
import gmpy2
from gmpy2 import mpz, next_prime, is_prime

random.seed(2026)

def nprime(x):
    return int(next_prime(mpz(x)))

def isp(x):
    return bool(is_prime(mpz(x)))

def sep_ok(x, y):
    """x, y = (num, den) with x < y.  True iff |k x - y| >= 1 for every integer k >= 1."""
    A, B = x
    C, E = y
    t = (C * B) // (E * A)            # floor(y/x) >= 1
    r = C * B - t * A * E             # (y - t x) * (E*B), in [0, A*E)
    return min(r, A * E - r) >= E * B

def lt(x, y):
    return x[0] * y[1] < y[0] * x[1]

def check_S(points):
    """Exhaustive check over all pairs.  points: list of (num, den).  Returns number of violating pairs."""
    pts = sorted(points, key=lambda z: (z[0] * 1, z[1]))  # placeholder, sorted properly below
    # sort by value exactly
    from functools import cmp_to_key
    def cmp(u, v):
        l, r = u[0] * v[1], v[0] * u[1]
        return -1 if l < r else (1 if l > r else 0)
    pts = sorted(points, key=cmp_to_key(cmp))
    bad = 0
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            if cmp(pts[i], pts[j]) == 0 or not sep_ok(pts[i], pts[j]):
                bad += 1
    return bad

class Block:
    def __init__(self, D, labels, H, G, p, q, Ns, points):
        self.D, self.labels, self.H, self.G, self.p, self.q = D, labels, H, G, p, q
        self.Ns, self.points = Ns, points

def r_of(q, D):
    return q // D

def allowed_label(l, Hs, roots):
    for H in Hs:
        if l % H == 0:
            return False
    for (p, r) in roots:
        z = l % p
        if z <= r or p - z <= r:
            return False
    return True

def first_allowed_start(base, roots):
    """Smallest l >= base with l mod p outside [-r, r] for every root (iterate to a fixed point)."""
    while True:
        moved = False
        for (p, r) in roots:
            z = base % p
            if z <= r:
                base += r + 1 - z
                moved = True
            elif p - z <= r:
                base += (p - z) + r + 1
                moved = True
        if not moved:
            return base

def build_block(all_pts, all_blocks, D, roots, nlabels, true_prime_G=True,
                skip_label_filter=False, forced_labels=None, small_q=False):
    """Append one block, following the paper's order: H first, then labels, then G."""
    Hs_old = [b.H for b in all_blocks]
    Ns_old = [N for b in all_blocks for N in b.Ns]
    # budget delta = 1/100 - sum 1/H_j
    from fractions import Fraction
    delta = Fraction(1, 100) - sum(Fraction(1, h) for h in Hs_old)
    lower = max([2, D, int(1 / delta) + 1] + Hs_old + Ns_old)
    H = nprime(lower)                                  # prime exceeding all required bounds
    Hs = Hs_old + [H]
    # existing max point
    if all_pts:
        M = max((n // d) + 1 for (n, d) in all_pts)
    else:
        M = 0
    base = max(2 * D, (4 * H) // D + 1, (M + 1) // D + 2)
    if forced_labels is not None:
        labels = list(forced_labels)
    else:
        base = first_allowed_start(base, roots) if not skip_label_filter else base
        labels = []
        l = base
        while len(labels) < nlabels:
            if skip_label_filter or allowed_label(l, Hs, roots):
                labels.append(l)
            l += 1
    # P must be primitive: all labels within a factor < 2 (checked)
    assert max(labels) < 2 * min(labels), "labels not obviously primitive"
    U = D * max(labels)
    maxB = max([d for (_, d) in all_pts], default=1)
    if small_q:
        L = U * maxB + 1
    else:
        L = max(2 * U ** 13, U * maxB) + 1
    G = -(-(L + 1) // H)                                # ceil
    if true_prime_G:
        G = nprime(G)
        while G in Hs:
            G = nprime(G + 1)
    else:
        Hprod = 1
        for h in Hs:
            Hprod *= h
        while gcd(G, Hprod) != 1:
            G += 1
    p = H * G
    q = p - 1
    pts, Ns = [], []
    for n in labels:
        pts.append((p * D * n, q))
        Ns.append(G * D * n)
    blk = Block(D, labels, H, G, p, q, Ns, pts)
    return blk

def invariants(blocks):
    """Check (I1)-(I4) of Definition 'admissible' and the near-integer bound.  Returns list of failures."""
    fails = []
    from fractions import Fraction
    # I2: H distinct primes > 2 ; H_j does not divide any N
    Hs = [b.H for b in blocks]
    if len(set(Hs)) != len(Hs) or any(h <= 2 or not isp(h) for h in Hs):
        fails.append("I2: private primes not distinct primes >2")
    for b in blocks:
        for N in b.Ns:
            for h in Hs:
                if N % h == 0:
                    fails.append("I2: H | N")
    # I4 budget
    if sum(Fraction(1, h) for h in Hs) >= Fraction(1, 100):
        fails.append("I4: budget")
    # I1 order: every point of block i exceeds every point of earlier blocks by more than 1
    for i, b in enumerate(blocks):
        lo = min((n * 1, d) for (n, d) in b.points)  # not used
        for (n, d) in b.points:
            for bj in blocks[:i]:
                for (n2, d2) in bj.points:
                    # n/d - n2/d2 > 1 ?
                    if not (n * d2 - n2 * d > d * d2):
                        fails.append("I1: ordering")
                        break
    # I3: a/H > 4 and a - m = m/q <= 1/(2 m^12) with m = D*n
    for b in blocks:
        for n, (num, den) in zip(b.labels, b.points):
            m = b.D * n
            if not (num > 4 * b.H * den):
                fails.append("I3: a/H<=4")
            if not (2 * m ** 13 <= b.q):
                fails.append("I3: near-integer bound")
    return fails

def grid_D(blocks):
    if not blocks:
        return 48
    Q = 1
    seen = set()
    for b in blocks:
        for N in b.Ns:
            if N not in seen:
                seen.add(N)
                Q *= N
    D = Q
    while D < 48:
        D *= 2
    for b in blocks:
        assert gcd(D, b.H) == 1
    return D

def all_points(blocks):
    return [pt for b in blocks for pt in b.points]

def digits(x):
    return len(str(x)) if x < 10 ** 5000 else int(gmpy2.log10(mpz(x))) + 1

def check_big(blocks, nsample=20000):
    """Exhaustive old-vs-new check for the LAST block; random sample of new-vs-new pairs."""
    from functools import cmp_to_key
    old = [pt for b in blocks[:-1] for pt in b.points]
    new = blocks[-1].points
    bad = 0
    def less(u, v): return u[0]*v[1] < v[0]*u[1]
    for x in old:
        for y in new:
            lo, hi = (x, y) if less(x, y) else (y, x)
            if not sep_ok(lo, hi): bad += 1
    import random as R
    R.seed(7)
    for _ in range(nsample):
        i, j = R.sample(range(len(new)), 2)
        lo, hi = (new[i], new[j]) if less(new[i], new[j]) else (new[j], new[i])
        if not sep_ok(lo, hi): bad += 1
    # old-old exhaustive
    bad += check_S(old)
    return bad

def report(tag, blocks):
    pts = all_points(blocks)
    t = time.time()
    bad = check_big(blocks) if len(pts) > 300 else check_S(pts)
    inv = invariants(blocks)
    print("%-52s points=%3d  blocks=%d  (S)-violating pairs=%d  invariant failures=%d  [%.1fs]"
          % (tag, len(pts), len(blocks), bad, len(inv), time.time() - t), flush=True)
    return bad, inv

if __name__ == "__main__":
    which = sys.argv[1]
    if which == "T1":
        # One round (D=48), true prime G for blocks 1,2 ; block 3 uses relaxed G (coprime to all H) for feasibility
        D = 48
        roots = []
        blocks = []
        for i, (nl, tp) in enumerate([(6, True), (6, True), (4, False)]):
            blk = build_block(all_points(blocks), blocks, D, roots, nl, true_prime_G=tp)
            blocks.append(blk)
            roots.append((blk.p, r_of(blk.q, D)))
            print("  block %d: H~1e%d  G~1e%d  labels~1e%d  (primeG=%s)" % (i + 1, digits(blk.H), digits(blk.G), digits(blk.labels[0]), tp), flush=True)
            report("T1 after block %d (one round, D=48)" % (i + 1), blocks)
    elif which == "T2":
        # Two rounds. Round 1: one block.  Round 2: grid D' = prod of old N's; one block with many labels.
        D = 48
        b1 = build_block([], [], D, [], 8, true_prime_G=True)
        blocks = [b1]
        report("T2 after round 1 (1 block, 8 labels)", blocks)
        D2 = grid_D(blocks)
        print("  round-2 grid D' has %d digits" % digits(D2), flush=True)
        b2 = build_block(all_points(blocks), blocks, D2, [], 4000, true_prime_G=False)
        blocks2 = blocks + [b2]
        print("  round-2 block: H~1e%d G~1e%d labels~1e%d  (G relaxed: coprime to all H)" % (digits(b2.H), digits(b2.G), digits(b2.labels[0])), flush=True)
        report("T2 after round 2 (4000 labels, correct grid)", blocks2)
    elif which == "C1":
        # Control: wrong grid in round 2 (power of two, NOT divisible by old N's)
        D = 48
        b1 = build_block([], [], D, [], 8, true_prime_G=True)
        blocks = [b1]
        D2 = 2 ** 1400
        b2 = build_block(all_points(blocks), blocks, D2, [], 4000, true_prime_G=False)
        report("C1 round 2 with WRONG grid D'=2^1400", blocks + [b2])
    elif which == "C2":
        # Control: second block in the same round uses labels that are multiples of first block's labels (no residue filter)
        D = 48
        b1 = build_block([], [], D, [], 6, true_prime_G=True)
        roots = [(b1.p, r_of(b1.q, D))]
        forced = [2 * n for n in b1.labels]
        b2 = build_block(all_points([b1]), [b1], D, roots, 0, true_prime_G=True, forced_labels=forced)
        report("C2 block 2 labels = 2 x block 1 labels (filter skipped)", [b1, b2])
    elif which == "C4":
        # Control: round 2 with correct grid but labels that are multiples of the old private prime H_1
        D = 48
        b1 = build_block([], [], D, [], 8, true_prime_G=True)
        D2 = grid_D([b1])
        base = (2 * D2 // b1.H + 1)
        forced = [b1.H * (base + t) for t in range(10)]
        b2 = build_block(all_points([b1]), [b1], D2, [], 0, true_prime_G=False, forced_labels=forced)
        report("C4 round 2 labels = multiples of old private prime H_1", [b1, b2])
