#!/usr/bin/env python3
"""Exact, single-threaded checks and small-instance reference code for the accompanying manuscript.

Python 3.9+, standard library only. Run with python3 -I -B verify.py.
For an extra timed campaign use --stress 61. Every oracle batch is a tuple of
integer masks. No numerical solver, network, external files or threads are used.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, prod
from random import Random
from time import monotonic

LAM = Q(1, 16)
TAU = ETA = Q(1, 65536)
ZERO, ONE = Q(0), Q(1)


def parts(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), ZERO)


def times(A, x):
    return [dot(row, x) for row in A]


def quad(A, x):
    return dot(x, times(A, x))


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def inverse(A):
    """Gauss-Jordan on positive definite matrices. Return inverse and det."""
    n = len(A)
    U = [list(map(Q, row)) + e for row, e in zip(A, eye(n))]
    det = ONE
    for j in range(n):
        pivot = U[j][j]
        assert pivot > 0
        det *= pivot
        U[j] = [v / pivot for v in U[j]]
        for i in range(n):
            if i != j and U[i][j]:
                c = U[i][j]
                U[i] = [x - c*y for x, y in zip(U[i], U[j])]
    return [row[n:] for row in U], det


def pow2_at_least(x):
    p = 1
    while p < x:
        p <<= 1
    return p


def gridpoint(x, N):
    return Q((x*N).__floor__(), N)


def cube(n):
    return [(tuple(sign*v for v in e), ONE)
            for e in eye(n) for sign in (1, -1)]


class Metric:
    """All computed entries and certification tests are rational."""

    def __init__(self, rows, z):
        self.z = z
        self.rows = rows
        self.n = n = len(z)
        self.m = m = len(rows)
        self.B = 64*m
        self.slacks = [c-dot(b, z) for b, c in rows]
        assert min(self.slacks) > 0
        A = self.A = [[v/s for v in b]
                      for (b, _), s in zip(rows, self.slacks)]
        C = list(zip(*A))
        self.H = [[dot(u, v) for u in C] for v in C]
        V, det = self.V, self.det = inverse(self.H)
        self.AV = [times(V, a) for a in A]
        ell = self.ell = [dot(u, v) for u, v in zip(A, self.AV)]
        assert sum(ell) == n and min(ell) >= 0 and max(ell) <= 1
        coeff = [u+LAM for u in ell]
        self.grad = [dot(coeff, col) for col in C]
        self.res2 = quad(V, self.grad)
        assert ZERO <= self.res2 <= m*(1+LAM)**2

    def score(self):
        # exp(16 Psi). This is for testing and certified shortcuts only.
        return self.det**8 * prod(c/s for (_, c), s in zip(self.rows, self.slacks))

    def hessian(self):
        P = [[dot(v, a) for a in self.A] for v in self.AV]
        C = list(zip(*self.A))
        W = []
        for i, a in enumerate(self.A):
            p2 = [v*v for v in P[i]]
            W.append([(3*self.ell[i]+LAM)*a[j] - 2*dot(p2, C[j])
                      for j in range(self.n)])
        return [[dot(x, y) for y in zip(*W)] for x in C]


def ratio_grid(n, m):
    D = n*n * 16**((n-1).bit_length()+1)
    B = 64*m
    delta = ETA / (32*n*B*B*D*D)
    return D, delta


def merge_blocks(blocks, M):
    assert M.res2 <= TAU**2
    kept = {}
    V = M.V
    for i in sorted(blocks):
        for j in kept:
            if 16*M.B*M.B*(V[i][i]+V[j][j]-2*V[i][j]) < 1:
                kept[j] |= blocks[i]
                break
        else:
            kept[i] = blocks[i]
    return kept


def join(left, right, L, R):
    """Sweep integer intervals in the weighted joining rule. Empty records allow any grid point."""
    W = sum(L.values()) + sum(R.values())
    if not W:
        return [x+y/2 for x, y in zip(left, right)], {}
    K = (16*W).bit_length()
    G = 1 << (K+1)
    events = {0: 0, G: 0}
    records = []
    for parent, charges in ((left, L), (right, R)):
        for (i, j), w in charges.items():
            a, b = left[i]-left[j], right[i]-right[j]
            c = abs(parent[i]-parent[j])
            assert c > 0
            records.append(((i, j), w, c))
            for h in range(K):
                if b:
                    start, stop = sorted(((-c-a)*(2*G)/b-G, (c-a)*(2*G)/b-G))
                    lo = min(G, max(0, start.__floor__()+1))
                    hi = min(G, max(0, stop.__ceil__()))
                else:
                    lo, hi = 0, G*int(abs(a) < c)
                if lo < hi:
                    events[lo] = events.get(lo, 0)+(w << h)
                    events[hi] = events.get(hi, 0)-(w << h)
                c /= 4
    charge = W
    for j in sorted(events):
        charge += events[j]
        if charge <= 16*W:
            break
    assert j < G
    t = Q(G+j, 2*G)
    v = [x+y*t for x, y in zip(left, right)]
    out = {}
    for pair, w, c in records:
        i, j = pair
        a = abs(v[i]-v[j])
        assert a > 0
        for _ in range(K):
            if a >= c:
                break
            w *= 2
            c /= 4
        assert a >= c
        out[pair] = w
    assert sum(out.values()) == charge
    return v, out


def separated(M, blocks):
    n = M.n
    D, delta = ratio_grid(n, M.m)
    layer = [([v*ETA/n for v in col], {}) for col in M.V]
    for i, j in combinations(blocks, 2):
        index = max((i, j), key=lambda r: abs(M.V[r][i]-M.V[r][j]))
        layer[index][1][i, j] = 1
    while len(layer) > 1:
        following = []
        for k in range(0, len(layer), 2):
            x, A = layer[k]
            if k+1 == len(layer):
                following.append((x, A))
            else:
                y, C = layer[k+1]
                following.append(join(x, y, A, C))
        layer = following
    v, charges = layer[0]
    x, cost = join(M.z, v, {}, charges)
    assert sum(cost.values()) <= D
    assert all(abs(x[i]-x[j]) >= delta for i, j in combinations(blocks, 2))
    assert quad(M.H, [u-z for u, z in zip(x, M.z)]) <= ETA**2
    assert all(dot(a, x) < c for a, c in M.rows)
    return x, delta


def chain(blocks, order):
    sets = [0]
    for i in order:
        sets.append(sets[-1] | blocks[i])
    return tuple(sets)


def rounded_row(n, order, values, delta):
    c = min(values)
    h = [y-c for y in values[1:-1]]
    total = sum(h)
    if not total:
        return None
    b = [ZERO]*n
    T = pow2_at_least(16*n/delta)
    for i, j, v in zip(order, order[1:], h):
        lo, hi = 0, T+1
        while hi-lo > 1:
            mid = (lo+hi)//2
            if total*mid <= T*v:
                lo = mid
            else:
                hi = mid
        assert total*lo <= T*v < total*(lo+1)
        b[i] += Q(lo, 2*T)
        b[j] -= Q(lo, 2*T)
    assert sum(b) == 0 and 0 < sum(map(abs, b)) <= 1
    return tuple(b)


def regular_offset(M, b, delta):
    v = quad(M.V, b)
    assert (delta/(3*(M.B+ETA)))**2 <= v <= 1
    J = pow2_at_least(16*(M.B+1)/delta)
    lo, hi = 0, 4*J
    while hi-lo > 1:
        j = (lo+hi)//2
        if j*j >= 16*J*J*v:
            hi = j
        else:
            lo = j
    u = Q(hi, J)
    rho = dot(b, M.z)+u
    assert 16*v <= u*u <= 25*v and delta/3 <= rho <= 6
    return rho


def center_grid(rows):
    m = len(rows)
    least = min(c for _, c in rows)
    return pow2_at_least(2**16*(1+64*(m-1))*m*m/(TAU*least))


def descent_step(cur, N):
    U = 1
    while U*U < cur.res2:
        U *= 2
    point = [gridpoint(y-d/(16*U), N)
             for y, d in zip(cur.z, times(cur.V, cur.grad))]
    h = [a-b for a, b in zip(point, cur.z)]
    assert quad(cur.H, h) < Q(1, 64)
    new = Metric(cur.rows, point)
    # Before rounding the Taylor coefficient down to 1/2 in Proposition 15,
    # the score ratio is <= exp(-r), r=(671/2048)*TAU^2.
    # Bound exp(-r) by 1/(1+r) to test descent using rational arithmetic.
    assert 4*new.score() <= (4 - TAU**2)*cur.score()
    return new


def try_center(rows, seed, N, limit):
    """Capped Newton proposals. Only an exact residual test can accept one."""
    if any(dot(b, seed) >= c for b, c in rows):
        seed = [ZERO]*len(seed)
    cur = Metric(rows, seed)
    for _ in range(limit):
        if cur.res2 <= TAU**2:
            return cur
        inv, _ = inverse(cur.hessian())
        step = times(inv, cur.grad)
        # Backtrack on the rational barrier score, with a fixed cap.
        for j in range(12):
            trial = [gridpoint(y-u/(1 << j), N) for y, u in zip(cur.z, step)]
            if all(dot(b, trial) < c for b, c in rows):
                cand = Metric(rows, trial)
                if cand.score() < cur.score():
                    cur = cand
                    break
        else:
            return None
    return cur if cur.res2 <= TAU**2 else None


def update(M, b, delta, stats, shortcut=True, newton=True):
    """Regular insertion with an optional, exactly certified faster attempt."""
    base = regular_offset(M, b, delta)
    before = M.score()
    if shortcut and newton:
        for rho in (Q(1, 2**14), Q(1, 64), Q(1, 2**24)):
            if rho < delta/4 or rho >= base:
                continue
            rows = M.rows+[(b, rho)]
            cur = try_center(rows, M.z, center_grid(rows), 48)
            if cur is not None and 32*cur.score() >= 33*before:
                stats['shortcut'] += 1
                return cur
    rows = M.rows+[(b, base)]
    N = center_grid(rows)
    cur = try_center(rows, M.z, N, 12) if newton else None
    stats['ordinary'] += 1
    if cur is None:
        cur = Metric(rows, M.z)
        upper = cur.score()
        least = min(c for _, c in rows)/(32*(1+M.B))
        while cur.res2 > TAU**2:
            assert cur.score() <= upper and min(cur.slacks) >= least
            cur = descent_step(cur, N)
            stats['descent'] += 1
    # The three case bounds in Proposition 13 give a score ratio >= 64/63
    # by exp(x) >= 1+x. See the unrounded lower bounds in constants().
    assert 63*cur.score() >= 64*before
    return cur


def decode(blocks, order, values, batch):
    """Return two masks (lower, upper) and required sets indexed by element."""
    c = min(values)
    P = chain(blocks, order)
    R = blocks.copy()
    for j in range(len(order)-2, -1, -1):
        search = order[j+1:]
        masks = tuple(P[j] | R[i] for i in search)
        answers = batch(masks)
        for i, v in zip(search, answers):
            assert v >= c
            if v > c:
                R[i] |= blocks[order[j]]
    lo = P[1] if values[0] > c else 0
    hi = P[-2] if values[-1] > c else P[-1]
    required = {j: R[i] for i in order for j in parts(blocks[i])}
    return lo, hi, required


def minimize(n, batch, *, shortcut=True, newton=True, trace=None):
    """Return (minimum, witness_mask, (forced_in, allowed, implication_masks), stats).

    batch accepts one tuple of masks and returns the tuple of exact numbers.
    A trace is optional. It is written after each operation and never read.
    """
    assert n >= 0
    stats = Counter()

    def ask(masks):
        assert 1 <= len(masks) <= n+1
        stats['rounds'] += 1
        stats['queries'] += len(masks)
        stats['width'] = max(stats['width'], len(masks))
        out = tuple(batch(masks))
        assert len(out) == len(masks)
        return out

    if n == 0:
        return ask((0,))[0], 0, (0, 0, {}), stats
    M = Metric(cube(n), [ZERO]*n)
    blocks = {i: 1 << i for i in range(n)}
    while True:
        assert M.res2 <= TAU**2
        old = len(blocks)
        blocks = merge_blocks(blocks, M)
        stats['merges'] += old-len(blocks)
        if len(blocks) > 1:
            x, delta = separated(M, blocks)
            order = sorted(blocks, key=lambda i: -x[i])
        else:
            x, delta = M.z, ONE
            order = list(blocks)
        P = chain(blocks, order)
        values = ask(P)
        b = rounded_row(n, order, values, delta)
        if trace is not None:
            trace.append((blocks.copy(), M.rows[-1], P, b, delta))
        if b is None:
            c = min(values)
            stats['terminal_blocks'] = len(order)
            rules = decode(blocks, order, values, ask)
            return c, P[values.index(c)], rules, stats
        assert dot(x, b) >= delta/3
        M = update(M, b, delta, stats, shortcut, newton)


def represents(rules, mask):
    lo, hi, required = rules
    return ((mask & lo) == lo and (mask | hi) == hi
            and all((required[i] & mask) == required[i] for i in parts(mask)))


# Everything below is a test harness. Only tests can see the complete truth
# table. The solver above receives no more than the answers to one batch.
def submodular(F, n):
    for i, j in combinations(range(n), 2):
        a, b = 1 << i, 1 << j
        for s in range(1 << n):
            if not (s & (a | b)):
                if F[s | a]+F[s | b] < F[s]+F[s | a | b]:
                    return False
    return True


def ground_truth(F):
    minimum = min(F)
    return [s for s, f in enumerate(F) if f == minimum]


def check_rules(F, rules):
    found = [s for s in range(len(F)) if represents(rules, s)]
    assert found == ground_truth(F)


def check_complete(F, shortcut=True, newton=True):
    n = len(F).bit_length()-1
    assert len(F) == 1 << n and submodular(F, n)
    trace, log = [], []

    def oracle(batch):
        assert type(batch) is tuple
        assert len(batch) <= n+1 and all(0 <= s < len(F) for s in batch)
        log.append(batch)
        return tuple(F[s] for s in batch)

    v, witness, rules, st = minimize(n, oracle, shortcut=shortcut,
                                     newton=newton, trace=trace)
    opt = ground_truth(F)
    assert v == min(F) == F[witness]
    check_rules(F, rules)
    assert st['rounds'] == len(log)
    assert st['queries'] == sum(map(len, log))
    if n:
        assert st['rounds'] == st['ordinary']+st['shortcut']+st['terminal_blocks']
        assert st['merges']+st['terminal_blocks'] == n
    for step, (blocks, (a, c), P, b, delta) in enumerate(trace):
        assert P == log[step] and P[0] == 0 and P[-1] == (1 << n)-1
        assert len(P) == len(blocks)+1
        assert sorted(t ^ u for t, u in zip(P, P[1:])) == sorted(blocks.values())
        assert all((t | u) == u for t, u in zip(P, P[1:]))
        for s in opt:
            assert all((s & C) in (0, C) for C in blocks.values())
            assert sum(a[i] for i in parts(s)) <= c
            if b is not None:
                assert sum(b[i] for i in parts(s)) <= delta/32
    return st


def constants():
    def exp4(x):
        return sum(x**i / factorial(i) for i in range(5))
    assert exp4(Q(7, 10)) > 2 and exp4(Q(288, 1000)) > Q(4, 3)
    penalty = TAU+LAM*ETA/2
    bounds = (LAM*(Q(3, 4)-Q(7, 10))-penalty,
              LAM*(-Q(38, 1000)+Q(1, 24)+Q(1, 64))-penalty,
              Q(1, 290)-LAM*Q(38, 1000)-penalty)
    assert min(bounds) > Q(1, 1024)
    assert 1 + 16*min(bounds) > Q(64, 63)
    assert 3*(Q(3, 4)-TAU/LAM)-Q(14, 10) > Q(1, 2)
    assert 3*TAU/LAM+Q(1, 2)+Q(3, 4) < 2
    assert (5+LAM)*Q(64, 49) <= 8
    assert Q(15, 16)-4*Q(17, 16)**2/16 > Q(1, 2)
    assert 1/(1+Q(671, 2048)*TAU**2) <= 1-TAU**2/4
    assert Q(1, 528) - 2*TAU**2/LAM > Q(1, 1024)
    assert 2*(Q(1, 2)+LAM) < 64*(LAM-TAU)


def ordered_partitions(n):
    for p in permutations(range(n)):
        for cuts in range(1 << (n-1)):
            blocks = {}
            for at, i in enumerate(p):
                if at == 0 or (cuts >> (at-1)) & 1:
                    rep = i
                    blocks[rep] = 0
                blocks[rep] |= 1 << i
            yield blocks


def check_one_chain(F, blocks):
    order = list(blocks)
    n = len(F).bit_length()-1
    k = len(order)
    P = chain(blocks, order)
    replies = [F[s] for s in P]
    c = min(replies)
    h = [0]+[v-c for v in replies[1:-1]]+[0]
    delta = ratio_grid(n, 2*n)[1]
    b = rounded_row(n, order, replies, delta)
    g = [y-x for x, y in zip(h, h[1:])]
    restricted = [s for s in range(1 << n)
                  if all((s & v) in (0, v) for v in blocks.values())]
    true = min(F[s] for s in restricted)
    for s in restricted:
        lhs = sum(a for a, i in zip(g, order) if s >> i & 1)
        assert lhs <= (0 if s in (0, P[-1]) else F[s]-c)
        if b is not None and F[s] == true:
            assert sum(b[i] for i in parts(s)) <= delta/32
    if b is None:
        assert true == c
        rules = decode(blocks, order, replies, lambda S: [F[s] for s in S])
        assert [s for s in range(len(F)) if represents(rules, s)] == [
            s for s in restricted if F[s] == true]
    else:
        # Coordinates span [0,1] in order. This test needs no oracle.
        x = [ZERO]*n
        for j, r in enumerate(order):
            x[r] = Q(k-1-j, k-1)
        assert dot(b, x) >= Q(1, 3*(k-1))
    return int(b is None)


def exhaustive():
    tables = chains = stops = 0
    distinct_parts = set()
    distinct_part_stops = set()
    distinct_reps = set()
    distinct_rep_stops = set()
    for tail in product((-1, 0, 1), repeat=7):
        f = (0,)+tail
        if submodular(f, 3):
            tables += 1
            for blocks in ordered_partitions(3):
                stop = check_one_chain(f, blocks)
                stops += stop
                chains += 1
                part_key = (f, tuple(blocks.values()))
                rep_key = (f, tuple(blocks.items()))
                distinct_parts.add(part_key)
                distinct_reps.add(rep_key)
                if stop:
                    distinct_part_stops.add(part_key)
                    distinct_rep_stops.add(rep_key)
    assert tables == 168 and chains == 4032 and stops == 1590
    assert len(distinct_parts) == 2184 and len(distinct_part_stops) == 507
    assert len(distinct_reps) == 3528 and len(distinct_rep_stops) == 1086
    return (tables, chains, len(distinct_parts), len(distinct_reps),
            stops, len(distinct_part_stops), len(distinct_rep_stops))


def skew_function(n, kind, rng):
    U = (1 << n)-1
    W = 1 << (n*n)
    weights = [1, 2, 11, W-1, W, W+1, 1 << (n*n+4)]
    base = rng.choice([-W*W, W*W+1, 0])
    mod = [rng.choice((-1, 0, 1))*rng.choice(weights) for _ in range(n)]
    edges = []
    for _ in range(rng.randint(1, 2*n+1)):
        i, j = rng.sample(range(n), 2)
        edges.append((1 << i, 1 << j, rng.randrange(1, U+1),
                      rng.choice(weights), rng.randrange(1, n)))
    F = []
    for s in range(U+1):
        v = base+sum(mod[i] for i in parts(s)) if kind else base
        for i, j, A, w, k in edges:
            if kind in (0, 1):
                v += w * int(bool(s & i) and not s & j)
            elif kind == 2:
                v += w * int(0 < (s & A) < A)
            elif kind == 3:
                v += w * min(bin(s & A).count('1'), k)
            elif kind == 4:
                v -= w * int((s & A) == A)
            elif kind == 5:
                v += w * int(bool(s & i) != bool(s & j))
        F.append(v)
    return F


def forced_chain(F, p):
    # Subtract greedy increments so every prefix has value F[0].
    prev, g = 0, {}
    for i in p:
        now = prev | (1 << i)
        g[i] = F[now]-F[prev]
        prev = now
    return [v-sum(g[j] for j in parts(s)) for s, v in enumerate(F)]


def stress_case(rng, sample):
    n = rng.randint(2, 8)
    F = skew_function(n, sample % 6, rng)
    assert submodular(F, n)
    order = rng.sample(range(n), n)
    R = {i: 1 << i for i in order}
    check_one_chain(F, R)
    assert check_one_chain(forced_chain(F, order), R) == 1
    opt = ground_truth(F)
    rows = cube(n)
    # Symmetric strips around the origin. Minima are protected by the offsets.
    for j in range(1+n//2):
        i, k = rng.sample(range(n), 2)
        if j % 2 == 0:
            raw = [int(i == r)-int(k == r) for r in range(n)]
        else:
            raw = [rng.randint(-9, 9) for _ in range(n)]
        a = tuple(Q(v, max(1, sum(map(abs, raw)))) for v in raw)
        rho = max([Q(1, 1 << (n*n+16))] +
                  [abs(sum(a[r] for r in parts(s))) for s in opt])
        rows.extend(((a, rho), (tuple(-u for u in a), rho)))
    M = Metric(rows, [ZERO]*n)
    assert M.res2 == 0
    blocks = merge_blocks(R, M)
    assert all((s & v) in (0, v) for s in opt for v in blocks.values())
    if len(blocks) == 1:
        assert check_one_chain(F, blocks)
        return n-1, 0
    x, delta = separated(M, blocks)
    p = sorted(blocks, key=lambda j: -x[j])
    ordered = {i: blocks[i] for i in p}
    check_one_chain(F, ordered)
    b = rounded_row(n, p, [F[s] for s in chain(blocks, p)], delta)
    if b is None:
        return n-len(blocks), 0
    rho = regular_offset(M, b, delta)
    assert dot(x, b) >= delta/3
    assert all(sum(b[i] for i in parts(s)) <= rho for s in opt)
    return n-len(blocks), 1


def bipartite_test():
    # Harvey's construction, with three vertices on each side.
    n = 6
    edges = [(1 << i, 1 << j) for i in range(3) for j in range(3, 6)]
    seen = set()
    for encoded in range(1 << len(edges)):
        selected = [edges[i] for i in parts(encoded)]
        F = [sum(1 for a, b in selected if s & a and not s & b)
             for s in range(1 << n)]
        opt = tuple(ground_truth(F))
        assert opt not in seen
        seen.add(opt)
        p = [3, 4, 5, 0, 1, 2]
        blocks = {i: 1 << i for i in p}
        values = tuple(F[s] for s in chain(blocks, p))
        assert max(values) == 0
        rules = decode(blocks, p, values, lambda S: [F[s] for s in S])
        check_rules(F, rules)
    assert len(seen) == 512
    return len(seen)


def join_tests():
    # Exact cancellation at t=1/2, at an interior grid point, and identically
    # zero non-designated projections. Vary both orientations and magnitudes.
    for n in range(2, 11):
        a = [Q(i*i-2*i, 1 << (4*i+1)) for i in range(n)]
        b = [(-2 if i % 3 else Q(-4, 3))*v for i, v in enumerate(a)]
        L, R = {}, {}
        for i, j in combinations(range(n), 2):
            if a[i] == a[j] and b[i] == b[j]:
                continue
            target = L if a[i] != a[j] and ((i+j) % 2 or b[i] == b[j]) else R
            target[i, j] = 1 << ((i*5+j) % 9)
        v, W = join(a, b, L, R)
        for side, costs in ((a, L), (b, R)):
            for (i, j), w in costs.items():
                assert abs(v[i]-v[j])*W[i, j]**2 >= abs(side[i]-side[j])*w*w
    a = [ONE, ZERO]
    b = [-2*ONE, ZERO]
    v, W = join(a, b, {(0, 1): 1}, {})
    assert v[0] != v[1] and W[0, 1] <= 16


def complete_suite():
    assert forced_chain([7, 9, 9, 11], [1, 0]) == [7]*4
    cases = [
        [17], [4, 4], [3, 6], [5, -1],
        [0, 0, 0, 0], [0, 1, 1, 0], [0, 1, -2, -3],
        [0, 1, 1, 1, 1, 1, 1, 0],
        [0, 1, 1, 0, 5, 6, 6, 5],
    ]
    # Both artificial endpoints need restoration. The first and last
    # representatives are forced. All other choices are free.
    cases.append([int(not (s & 1))+int(bool(s & 2)) for s in range(8)])
    for n, w in ((4, 1 << 4096), (5, 1 << 25), (6, 1 << 36)):
        cases.append([w*int(bool(s & 1) and not s & 4)
                      +(w-1)*int(bool(s & 4) and not s & 1)
                      +7*int(bool(s & 8) and not s & 2)-2*int(bool(s & 1))
                      +int(bool(s & 4))+2*int(bool(s & 8))+w*w
                      for s in range(1 << n)])
    cases.append([Q(v, (1 << 4096)+1)-Q(17, 13) for v in cases[10]])
    total = Counter()
    for F in cases:
        total.update(check_complete(F))
    # Literal bounded-step recentering (Section 6), including the short center grid and descent steps.
    for n in (2, 3):
        F = [(1 << (n*n))*int(bool(s & 1) and not s & 2)
             for s in range(1 << n)]
        st = check_complete(F, shortcut=False, newton=False)
        assert st['descent'] and st['ordinary'] and not st['shortcut']
        total.update(st)
    assert total['merges'] and total['shortcut'] and total['descent']
    return len(cases)+2, total


def few_values(n, batch, levels):
    """Given an upper bound on the number of levels, return the value, one witness and all rules."""
    assert levels >= 3
    full = (1 << n)-1
    bits = [1 << i for i in range(n)]
    small = {sum(t) for j in range(min(n, max(2, levels-2))+1)
             for t in combinations(bits, j)}
    first = tuple(sorted(small | {full ^ b for b in ([0]+bits if levels == 3 else small)}))
    values = dict(zip(first, batch(first)))
    intervals = {}
    for L in [0]+bits:
        for absent in [0]+bits:
            H = full ^ absent
            if L & absent:
                continue
            free = [b for b in bits if b & (H ^ L)]
            if levels == 3:
                A = L | sum(t for t in free if values[L | t] <= values[L])
                candidates = (A if values[L] <= values[H] else H,)
            elif not free:
                candidates = (L,)
            else:
                top = max(values[L | t] for t in free)
                C = L | sum(t for t in free if values[L | t] < top)
                candidates = [C]
                for j in range(min(levels-4, len(free))+1):
                    for extra in combinations(free, j):
                        P, Q = L | sum(extra), H ^ sum(extra)
                        candidates.append(P | sum(t for t in free if not P & t
                                                  and values[P | t] <= values[P]))
                        candidates.append(Q ^ sum(t for t in free if Q & t
                                                  and values[Q ^ t] <= values[Q]))
            intervals[L, absent] = candidates
    second = tuple(sorted({s for sets in intervals.values() for s in sets} - values.keys()))
    if second:
        values.update(zip(second, batch(second)))
    scores = {pin: min(values[s] for s in sets) for pin, sets in intervals.items()}
    v = scores[0, 0]
    lower = sum(b for b in bits if scores[0, b] > v)
    upper = sum(b for b in bits if scores[b, 0] == v)
    req = {i: a | sum(b for b in bits if b != a and scores[a, b] > v)
           for i, a in enumerate(bits)}
    return v, min(intervals[0, 0], key=values.get), (lower, upper, req)


def balanced(n, batch):
    """Learn a zero family given a zero-valued standard prefix chain."""
    req = [1 << i for i in range(n)]
    layers = {}

    def split(a, b):
        if b-a <= 1:
            return 0
        m = (a+b)//2
        height = 1+max(split(a, m), split(m, b))
        layers.setdefault(height, []).append((a, m, b))
        return height

    split(0, n)
    for h in sorted(layers):
        pairs = []
        masks = []
        for a, m, b in layers[h]:
            for i in range(m, b):
                for j in range(a, m):
                    X = sum(1 << u for u in range(a, m) if not (req[u] >> j & 1))
                    pairs.append((i, j))
                    masks.append(((1 << a)-1) | X | req[i])
        for (i, j), value in zip(pairs, batch(tuple(masks))):
            if value:
                req[i] |= 1 << j
    return (0, (1 << n)-1, dict(enumerate(req)))


def check_short_tables(F, n, levels):
    log = []

    def batch(masks):
        assert type(masks) is tuple and masks
        log.append(masks)
        return tuple(F[x] for x in masks)

    value, witness, rules = few_values(n, batch, levels)
    assert len(log) <= 2 and sum(map(len, log)) <= 5*(n+1)**max(2, levels-2)
    assert value == min(F) == F[witness]
    check_rules(F, rules)
    if levels == 3:
        # The single-set algorithm uses only the n+2 specified replies.
        full = (1 << n)-1
        guess = full if F[full] < F[0] else sum(1 << i for i in range(n) if F[1 << i] <= F[0])
        assert guess == witness
    if all(F[(1 << j)-1] == min(F) for j in range(n+1)):
        log.clear()
        rules = balanced(n, lambda masks: tuple(v-value for v in batch(masks)))
        assert len(log) <= (n-1).bit_length()
        assert sum(map(len, log)) == n*(n-1)//2
        check_rules(F, rules)


def output_tests():
    # Directed matchings give exactly the prescribed number of values.
    for levels in (5, 6):
        k = levels-1
        F = [sum(int(bool(s & (1 << i) and not s & (1 << (i+k))))
                 for i in range(k)) for s in range(1 << (2*k))]
        assert submodular(F, 2*k) and set(F) == set(range(levels))
        check_short_tables(F, 2*k, levels)
    for n in range(1, 4):
        for levels, alphabet in [(3, (0, 1, 2)), (3, (0, 1, 3)),
                                 (3, (0, 2, 3)), (4, (0, 1, 2, 4))]:
            for F in product(alphabet, repeat=1 << n):
                if submodular(F, n):
                    check_short_tables(F, n, levels)
    for n in range(2, 8):
        full = (1 << n)-1
        domain = range(full+1)
        prefixes = {(1 << i)-1 for i in range(n+1)}
        B = (1 << (n//2))-1
        A = full ^ B
        base = [min(2, bin(s & A).count('1'), bin(B & ~s).count('1')) for s in domain]
        assert submodular(base, n) and all(base[x] == 0 for x in prefixes)
        check_short_tables(base, n, 3)
        for i in parts(A):
            for j in parts(B):
                T = B ^ (1 << i) ^ (1 << j)
                alt = base.copy()
                assert alt[T] == 1 and T not in prefixes
                alt[T] = 0
                assert submodular(alt, n)
                check_short_tables(alt, n, 3)
        for T in domain:
            d = [int(bool(T & ~s))+int(bool(s & ~T)) for s in domain]
            raised = d.copy()
            raised[T] += 1
            assert min(d) == 0 and min(raised) == 1
            for F in (d, raised):
                assert submodular(F, n)
                check_short_tables(F, n, 3)
                if T not in (0, full):
                    G = [2*v-int(x in (0, full)) for x, v in enumerate(F)]
                    assert submodular(G, n)
                    assert ground_truth(G) == ([T] if F is d else [0, full])
                    check_short_tables(G, n, 4)
            if T in prefixes:
                continue
            p = 1 << max(parts(T))
            q = 1 << min(parts(full ^ T))
            G = [int(bool(s & p and T & ~s))+int(bool(not s & q and s & ~T))
                 for s in domain]
            assert G[T] == 0
            for at_target in (0, 1):
                G[T] = at_target
                assert submodular(G, n) and all(G[x] == 0 for x in prefixes)
                check_short_tables(G, n, 3)



def main():
    if not __debug__:
        raise RuntimeError("Run without -O. These checks use assert.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--stress", type=int, default=0,
                        help="additional seconds of single-threaded exact checks")
    args = parser.parse_args()
    output_tests()
    print("PASS  few distinct values, single-set perturbations and balanced decoding", flush=True)
    constants()
    join_tests()
    print("PASS  exact progress constants and cancellation tests", flush=True)
    a, b, bp, br, c, cp, cr = exhaustive()
    print(f"PASS  {a} normalized ternary tables, {b} permutation-and-split trials "
          f"({bp} distinct table/ordered-partition pairs; {br} retaining reps), "
          f"{c} terminal trials ({cp} distinct; {cr} retaining reps)", flush=True)
    print(f"PASS  {bipartite_test()} distinct bipartite cut families", flush=True)
    rng = Random(20261222)
    metrics = [stress_case(rng, i) for i in range(96)]
    print(f"PASS  {len(metrics)} skewed metrics, {sum(m for m, _ in metrics)} "
          f"merges, {sum(k for _, k in metrics)} nonzero cuts", flush=True)
    count, st = complete_suite()
    print(f"PASS  {count} full runs, {st['rounds']} batches, {st['queries']} "
          f"queries, {st['merges']} merges, {st['ordinary']} regular insertions, "
          f"{st['shortcut']} certified shortcuts, {st['descent']} descent steps",
          flush=True)
    if args.stress > 0:
        start = monotonic()
        i = merges = cuts = runs = 0
        while monotonic()-start < args.stress:
            a, b = stress_case(rng, i)
            merges += a
            cuts += b
            if i % 15 == 0:
                n = 2+(runs % 2)
                st = check_complete(skew_function(n, (runs//2) % 6, rng))
                merges += st['merges']
                cuts += st['ordinary']+st['shortcut']
                runs += 1
            i += 1
        print(f"PASS  {args.stress}s extra stress, {i} metrics, {runs} full "
              f"runs, {merges} merges, {cuts} cuts", flush=True)
    print("PASS")


if __name__ == "__main__":
    main()
