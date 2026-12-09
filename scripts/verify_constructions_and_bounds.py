#!/usr/bin/env python3
"""Exact finite graph checks for the preprint, using integer adjacency masks.

Run without optimization. All search orders and pseudorandom test seeds are fixed.
By default write verification_summary.json; --json emits the construction results
to standard output for the master runner.
"""
import argparse
import json
import os
import subprocess
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb as binomial, factorial
from pathlib import Path
from random import Random
from tempfile import NamedTemporaryFile

if not __debug__:
    raise RuntimeError("Graph checks require assertions to be enabled.")


def require(test, message):
    if not test:
        raise ValueError(message)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def bits(items):
    result = 0
    for v in items:
        result |= 1 << v
    return result


def universe(g):
    return (1 << len(g)) - 1


def graph(n, edges=()):
    adj = [0] * n
    for x, y in edges:
        if x == y or not (0 <= x < n and 0 <= y < n):
            raise ValueError("invalid edge")
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    return tuple(adj)


def edges(g):
    for u, row in enumerate(g):
        for v in vertices(row & ~((1 << (u + 1)) - 1)):
            yield u, v


def cycle(n):
    return graph(n, ((i, (i + 1) % n) for i in range(n)))


def path(n):
    return graph(n, ((i, i + 1) for i in range(n - 1)))


def complement(g):
    return tuple(universe(g) ^ (row | (1 << i)) for i, row in enumerate(g))


def disjoint(parts):
    out = []
    for part in parts:
        offset = len(out)
        out.extend(row << offset for row in part)
    return tuple(out)


def substitute(base, parts):
    if len(base) != len(parts):
        raise ValueError("one graph per fibre required")
    start = 0
    masks = []
    for part in parts:
        masks.append(universe(part) << start)
        start += len(part)
    out = list(disjoint(parts))
    for i, mask in enumerate(masks):
        outside = 0
        for j in vertices(base[i]):
            outside |= masks[j]
        for u in vertices(mask):
            out[u] |= outside
    return tuple(out)


def biclique(a, b):
    return substitute(path(2), [graph(a), graph(b)])


def rooted_tree(depth, arity):
    if depth < 0 or arity < 1:
        raise ValueError("depth >= 0, arity >= 1")
    n = sum(arity ** i for i in range(depth + 1))
    return graph(n, (((i - 1) // arity, i) for i in range(1, n)))


def t9():
    # Spine 0,1,2,3 = a,b,c,d. Leaves 4,5 at a, 6 at b, 7 at c, 8 at d.
    return graph(9, [(0, 1), (1, 2), (2, 3), (0, 4), (0, 5),
                     (1, 6), (2, 7), (3, 8)])


def valid_image(g, h, image, domains=None):
    if len(image) != len(h) or len(set(image)) != len(h):
        return False
    if any(v < 0 or v >= len(g) for v in image):
        return False
    if domains is not None and any(not (mask >> v & 1) for mask, v in zip(domains, image)):
        return False
    return all((h[i] >> j & 1) == (g[image[i]] >> image[j] & 1)
               for i, j in combinations(range(len(h)), 2))


def twin_classes(g):
    """Pairwise interchangeable vertices, also for a clique of true twins."""
    open_groups, closed_groups = {}, {}
    for i, row in enumerate(g):
        open_groups[row] = open_groups.get(row, 0) | (1 << i)
        key = row | (1 << i)
        closed_groups[key] = closed_groups.get(key, 0) | (1 << i)
    return tuple(open_groups[row] | closed_groups[row | (1 << i)] for i, row in enumerate(g))


def find_induced(g, h, domains=None):
    n, m = len(g), len(h)
    if m > n:
        return None
    degree = tuple(size(row) for row in g)
    required = tuple(size(row) for row in h)
    allowed = [bits(i for i, deg in enumerate(degree) if d <= deg <= n - m + d)
               for d in required]
    if domains is not None:
        if len(domains) != m:
            raise ValueError("one domain per pattern vertex required")
        allowed = [a & b for a, b in zip(allowed, domains)]
    # With external domains only true host automorphisms preserving every domain are safe.
    twins = twin_classes(g)
    if domains is not None:
        signature = [bits(j for j, d in enumerate(domains) if d >> i & 1) for i in range(n)]
        groups = {}
        for i, s in enumerate(signature):
            groups[s] = groups.get(s, 0) | (1 << i)
        twins = [t & groups[s] for t, s in zip(twins, signature)]
    mapping = [-1] * m

    def search(left, candidates):
        if not left:
            return tuple(mapping)
        p = min(vertices(left), key=lambda x: (size(candidates[x]), -required[x], x))
        rest = left ^ (1 << p)
        pool = candidates[p]
        while pool:
            bit = pool & -pool
            v = bit.bit_length() - 1
            pool &= ~twins[v]
            smaller = candidates.copy()
            joined = 0
            for q in vertices(rest):
                constraint = g[v] if h[p] >> q & 1 else ~(g[v] | bit)
                smaller[q] &= constraint
                if not smaller[q]:
                    break
                joined |= smaller[q]
            else:
                if size(joined) >= size(rest):
                    mapping[p] = v
                    result = search(rest, smaller)
                    if result is not None:
                        return result
        return None

    result = search(universe(h), allowed)
    if result is not None:
        assert valid_image(g, h, result, domains)
    return result


def stable(g, mask):
    return all(not (g[v] & mask) for v in vertices(mask))


def triangle_free(g):
    return all(not (g[u] & g[v]) for u, v in edges(g))


def clique_number(g):
    best = 0

    def extend(pool, count):
        nonlocal best
        best = max(best, count)
        # Colour the candidates greedily. Each colour contributes at most one
        # vertex to any clique that extends the current one.
        order, remaining, color = [], pool, 0
        while remaining:
            color += 1
            eligible = remaining
            while eligible:
                bit = eligible & -eligible
                v = bit.bit_length() - 1
                order.append((v, color))
                remaining ^= bit
                eligible &= ~(bit | g[v])
        for v, bound in reversed(order):
            if count + bound <= best:
                break
            extend(pool & g[v], count + 1)
            pool ^= 1 << v

    extend(universe(g), 0)
    return best


def weighted_alpha(g, weights, mask=None):
    @lru_cache(None)
    def rec(s):
        if not s:
            return 0
        bit = s & -s
        i = bit.bit_length() - 1
        return max(rec(s ^ bit), weights[i] + rec(s & ~(bit | g[i])))
    return rec(universe(g) if mask is None else mask)


def mycielski(g):
    n = len(g)
    es = list(edges(g))
    for u, v in edges(g):
        es.extend([(n + u, v), (n + v, u)])
    es.extend((n + u, 2 * n) for u in range(n))
    return graph(2 * n + 1, es)


def shift(n):
    pairs = list(combinations(range(n), 2))
    return graph(len(pairs), ((i, j) for i, j in combinations(range(len(pairs)), 2)
                              if pairs[i][1] == pairs[j][0]))


def kneser(n, k):
    masks = [bits(s) for s in combinations(range(n), k)]
    return graph(len(masks), ((i, j) for i, j in combinations(range(len(masks)), 2)
                              if not masks[i] & masks[j]))


def heawood():
    return graph(14, ((i, 7 + (i + d) % 7) for i in range(7) for d in (0, 1, 3)))


def distance(g, u, v):
    frontier, seen, d = 1 << u, 1 << u, 0
    while frontier:
        if frontier >> v & 1:
            return d
        neigh = 0
        for x in vertices(frontier):
            neigh |= g[x]
        frontier = neigh & ~seen
        seen |= frontier
        d += 1
    return float("inf")


def crown(m):
    return graph(2 * m, ((i, m + j) for i in range(m) for j in range(m) if i != j))


try:
    size = int.bit_count
except AttributeError:
    def size(mask):
        return bin(mask).count("1")


def induced(g, selected):
    return graph(len(selected), ((i, j) for i, j in combinations(range(len(selected)), 2)
                                 if g[selected[i]] >> selected[j] & 1))


def colourable(g, palette):
    """Exact saturation-order colouring with canonical first appearances of colours."""
    all_vertices = (1 << len(g)) - 1

    def search(left, used, forbidden):
        if not left:
            return True
        u = max(vertices(left), key=lambda i: (size(forbidden[i]), size(g[i] & left)))
        rest = left ^ (1 << u)
        for colour in range(min(palette, used + 1)):
            bit = 1 << colour
            if forbidden[u] & bit:
                continue
            new = forbidden.copy()
            for v in vertices(g[u] & rest):
                new[v] |= bit
            if search(rest, max(used, colour + 1), new):
                return True
        return False

    return search(all_vertices, 0, [0] * len(g))


def chi(g):
    return next(c for c in range(len(g) + 1) if colourable(g, c))


def k4_free(g):
    for a, b in edges(g):
        common = g[a] & g[b]
        if any(g[c] & common for c in vertices(common)):
            return False
    return True


def book(g):
    return max((size(g[a] & g[b]) for a, b in edges(g)), default=0)


def comb(legs, handle=2):
    spine = legs + 1 + handle
    return graph(spine + legs, list(edges(path(spine))) +
                 [(i + 1, spine + i) for i in range(legs)])


def independent(g, subset):
    mask = sum(1 << v for v in subset)
    return all(not (g[v] & mask) for v in subset)


def audit_shade(g, centers, parents, last, chosen):
    """Reconstruct a packing, its unique first-layer owners, and every conflict arc."""
    all_vertices = set(range(len(g)))
    require(set(centers) | set(parents) | set(last) == all_vertices and
            len(centers) + len(parents) + len(last) == len(g), "layers do not partition")
    require(independent(g, centers) and independent(g, parents), "unstable layer")
    center_rank = {v: r for r, v in enumerate(centers)}
    centermask = sum(1 << v for v in centers)
    parentmask = sum(1 << v for v in parents)
    owners = {}
    for p in parents:
        ns = list(vertices(g[p] & centermask))
        require(len(ns) == 1, "nonprivate center")
        owners[p] = center_rank[ns[0]]
    es = []
    for i, x in enumerate(last):
        ps = list(vertices(g[x] & parentmask))
        require(not g[x] & centermask and ps and chosen[x] in ps, "bad distance-two layer")
        require(owners[chosen[x]] == min(owners[p] for p in ps), "assignment not earliest")
        for j in range(i):
            y = last[j]
            if not g[x] >> y & 1:
                continue
            require(owners[chosen[x]] != owners[chosen[y]], "common owner within a shade")
            xy = bool(g[chosen[x]] >> y & 1)
            yx = bool(g[chosen[y]] >> x & 1)
            if xy or yx:
                require(xy != yx and xy == (owners[chosen[x]] > owners[chosen[y]]),
                        "conflict points in wrong direction")
                es.append((i, j))
    return graph(len(last), es)


def canonical_tree(g):
    def branch(v, p):
        return '(' + ''.join(sorted(branch(w, v) for w in vertices(g[v]) if w != p)) + ')'
    return min(branch(v, -1) for v in range(len(g)))


def trees_of_order(n):
    trees = [graph(1)]
    for size in range(1, n):
        new = {}
        for g in trees:
            for v in range(size):
                h = graph(size + 1, list(edges(g)) + [(v, size)])
                new.setdefault(canonical_tree(h), h)
        trees = list(new.values())
    return trees


T9 = comb(3)
A10 = comb(3, 3)
B10 = graph(10, list(edges(path(7))) + [(2, 7), (3, 8), (4, 9)])


def embed(g, tree, pinned=None):
    if pinned is None:
        return find_induced(g, tree)
    domains = [universe(g)] * len(tree)
    for v, image in pinned.items():
        domains[v] = 1 << image
    return find_induced(g, tree, domains)


ORDER = [0, 1, 6, 4, 9, 7, 10, 2, 3, 5, 8]
CHORDS = [(0, 2), (0, 3), (0, 5), (0, 7), (0, 8), (0, 10), (1, 9), (4, 6)]
ROWS = [(0,), (0, 1), (1, 2, 4, 6, 7, 9), (1, 2, 3, 4, 6, 7, 9, 10),
        (0, 4), (1, 2, 4, 5, 6, 7, 9, 10), (0, 6), (1, 4, 6, 7, 9),
        (1, 2, 3, 4, 6, 8, 9, 10), (0, 9), (1, 4, 6, 7, 9, 10)]
CLONE = {0, 1, 3, 4, 5, 6, 7, 9}


def groetzsch():
    f = mycielski(graph(5, ((i, (i + 1) % 5) for i in range(5))))
    x = graph(11, list(edges(f)) + CHORDS)
    g = graph(33, list(edges(x)) + [(v, 11 + j) for j, row in enumerate(ROWS) for v in row]
              + [(11 + j, 22 + j) for j in range(11)])
    got = audit_shade(g, [22 + j for j in ORDER], list(range(11, 22)),
                      list(range(11)), {v: 11 + v for v in range(11)})
    require(got == f and chi(f) == 4 and book(f) == 0, "wrong conflict graph")
    require(k4_free(g) and embed(g, T9) is None, "invalid host")
    require(chi(x) == 4 and chi(g) == 4, "wrong host chromatic numbers")
    require(max(chi(induced(x, list(row))) for row in ROWS) == 3,
            "wrong local parent palette")
    # In the labelling of comb(3), 0 and 6 are the interchangeable leaves at vertex 1.
    twin_pairs = [(a, b) for a, b in combinations(range(9), 2) if T9[a] == T9[b]]
    require(twin_pairs == [(0, 6)], "unexpected tree twins")
    short = induced(T9, list(range(6)) + [7, 8])
    require(all(embed(g, short, {0: z}) is None for z in CLONE), "unsafe twin expansion")
    mask = sum(1 << z for z in CLONE)
    require(all(row & mask for row in f), "minimum conflict degree will not grow")
    require(all(any(x[i] & x[j] & mask for j in vertices(x[i])) for i in range(11)),
            "a base vertex would miss the heavy edges")
    # Starting a packing at x_0 removes every triangle-supported last-layer edge.
    # Further clones of x_0 see only its neighbours. Other cloned base vertices
    # are adjacent to x_0, so none of them can enter the second layer.
    require(x[0] == (1 << 11) - 2, "x_0 misses another base vertex")
    distant = {v for v in range(33) if v != 0 and not (g[0] >> v & 1)}
    require(all(not g[a] & g[b] for a, b in edges(g) if a in distant and b in distant),
            "a triangle-supported edge survived the alternative packing")
    return dict(host_order=len(g), chromatic_number=chi(f), expandable_bags=sorted(CLONE),
                alternative_packing_conflict_edges=0)


def square_strip(n, diagonal_only=False):
    e = list(edges(path(n))) + [(i, n + i) for i in range(n)]
    e += [(n + i, 2 * n + i) for i in range(n)]
    if not diagonal_only:
        e.extend((n + i, i - 2) for i in range(2, n, 2))
    return graph(3 * n, e)


def threshold_witnesses():
    # Off-diagonal rows list path positions seen by the parent with that row index.
    def example(order, rows):
        n = len(order)
        require(sorted(order) == list(range(n)) and len(rows) == n, "bad order")
        extra = []
        for p, row in enumerate(rows):
            for x in row:
                require(abs(x - p) > 1 and order.index(x) < order.index(p), "bad contact")
                extra.append((x, n + p))
        return graph(3*n, list(edges(square_strip(n, True))) + extra)

    small = example([0, 1, 2, 3, 4, 6, 8, 9, 7, 5],
                    [(), (), (0,), (), (2,), (7,), (), (9,), (), ()])
    require(book(small) == 0 and embed(small, T9) is None
            and embed(small, A10) is None and embed(small, B10) is None,
            "ten-position example contains a target")
    larger = example(
        [6, 5, 4, 7, 3, 1, 0, 2, 11, 9, 8, 10],
        [(3, 4, 5, 6, 7), (3, 4, 5, 6, 7), (0, 4, 5, 6, 7), (5, 6, 7),
         (6,), (), (), (4,), (0, 1, 2, 3, 4, 5, 6), (0, 1, 2, 3, 4, 5, 6, 7, 11),
         (0, 1, 2, 3, 4, 5, 6, 7, 8), (0, 1, 2, 3, 4, 5, 6, 7)])
    require(embed(larger, B10) is None, "twelve-position symmetric tree present")
    return dict(ten_position_vertices=len(small), twelve_position_vertices=len(larger))


def strips_and_census():
    # A connected pattern of diameter d uses indices of span at most 2d.
    # A shift by an even integer preserves all local rules.
    h = square_strip(16)
    require(book(h) == 0 and embed(h, A10) is not None, "positive control")
    require(embed(h, comb(4)) is None and embed(h, comb(3, 4)) is None,
            "forbidden square-strip extension present")
    require(embed(comb(5), comb(4)) is not None, "comb containment failed")
    all_trees = trees_of_order(10)
    empty = square_strip(10, True)
    square = square_strip(20)
    classes = ("neither", "square_only", "diagonal_only", "both")
    codes = {label: [] for label in classes}
    for tree in all_trees:
        in_empty = embed(empty, tree) is not None
        in_square = embed(square, tree) is not None
        codes[classes[2 * in_empty + in_square]].append(canonical_tree(tree))
    counts = [len(codes[label]) for label in classes]
    require(len(all_trees) == 106, "incorrect free-tree census")
    require(counts == [71, 2, 1, 32], "template census changed")
    require(all(canonical_tree(t) in codes["both"] for t in (A10, B10)),
            "a forced extension is missing from one of the templates")
    return dict(zip(classes, counts), canonical_codes={k: sorted(v) for k, v in codes.items()})


def path_fork(n, row):
    # The middle three positions induce a path. Its first or last vertex sees
    # the parent. A second parent-neighbour misses all three path positions.
    for start in range(n - 2):
        triple = 7 << start
        if row & triple in (1 << start, 1 << (start + 2)):
            if row & ~(triple | (triple << 1) | (triple >> 1)):
                return True
    return False


def row_tests():
    totals = []
    for n in (8, 10, 12, 14):
        tested = survivors = 0
        all_edges = (1 << (n - 1)) - 1
        for i in range(n):
            own = 1 << i
            for row in range(1 << n):
                if not row & own or (row << 1 | row >> 1) & own or row == own:
                    continue
                tested += 1
                if path_fork(n, row):
                    continue
                survivors += 1
                require((row | (row >> 1)) & all_edges == all_edges, "missed a path edge")
                for j in (i - 2, i + 2):
                    if 0 <= j < n:
                        require(row >> j & 1, "missing distance-two contact")
        totals.append((tested, survivors))
    require(totals == [(312, 64), (1526, 198), (7156, 598), (32754, 1774)],
            "row count changed")
    return totals


def possible_dense_sets(n):
    # Build from left to right. No two nonprivate positions can be two apart.
    # Three successive private roots j,j+1,j+2 complete the handle if
    # j>=1 and j+5<n. Only prefixes already violating one of these are pruned.
    def extend(i, mask):
        if i == n:
            yield mask
            return
        if not (3 <= i <= n - 4 and not mask & (3 << (i - 2))):
            yield from extend(i + 1, mask)
        if i < 2 or not mask & (1 << (i - 2)):
            yield from extend(i + 1, mask | (1 << i))
    return extend(0, 0)


def schedule_tests(d):
    n = 6 * d + 16
    profiles = markings = forced = 0
    for mask in possible_dense_sets(n):
        profiles += 1
        positions = [i for i in range(n) if mask >> i & 1]
        for first in combinations(positions, min(d + 1, len(positions))):
            markings += 1
            late = mask ^ sum(1 << i for i in first)
            # The earliest nonprivate row misses all late diagonals and covers every edge.
            if late & (late << 1):
                continue
            # For each early row, both neighbours of every late diagonal must be hits.
            mandatory = ((late << 1) | (late >> 1)) & ((1 << n) - 1)
            require(len(first) > d and mandatory & (mandatory >> 1),
                    "a schedule escaped the common edge")
            forced += 1
    require(forced > 0, "vacuous schedule check")
    return dict(profiles=profiles, markings=markings, surviving=forced)


FORK = graph(5, [(0, 1), (1, 2), (1, 3), (2, 4)])
STAR = graph(4, [(0, 1), (1, 2), (1, 3)])
BRANCHES = (FORK, STAR, path(2))
TREE_ORDER = 1 + sum(len(tree) - 1 for tree in BRANCHES)


def glue_roots(branches):
    es, offset = [], 0
    for branch in branches:
        es.extend(((offset + i if i else 0), offset + j) for i, j in edges(branch))
        offset += len(branch) - 1
    return graph(1 + offset, es)


def components(g, mask):
    while mask:
        frontier = mask & -mask
        reached = frontier
        while frontier:
            adjacent = 0
            for v in vertices(frontier):
                adjacent |= g[v]
            frontier = adjacent & mask & ~reached
            reached |= frontier
        yield reached
        mask ^= reached


def module(g, part, within):
    return all((g[v] & part) in (0, part) for v in vertices(within & ~part))


def module_trace(g, u, within):
    return all(module(g, part, within) for part in components(complement(g), u))


def coloring_oracle(g):
    """Brute stable-set deletion recurrence, independent of the module proof."""
    @lru_cache(None)
    def chi(s):
        if not s:
            return 0
        bit = s & -s
        best = size(s)
        rest = s ^ bit
        t = rest
        while True:
            if stable(g, t | bit):
                best = min(best, 1 + chi(rest ^ t))
            if t == 0:
                break
            t = (t - 1) & rest
        return best
    return chi


def all_modules_minimal(g, chi):
    n, full = len(g), universe(g)
    modules = [m for m in range(1, full + 1) if module(g, m, full)]
    for colors in product(range(chi(full)), repeat=n):
        if any(colors[i] == colors[j] for i, j in edges(g)):
            continue
        if all(len({colors[i] for i in vertices(m)}) == chi(m) for m in modules):
            return colors
    raise AssertionError("no simultaneous module-minimal colouring")


def local_exhaustion():
    n = 5
    pairs = list(combinations(range(n), 2))
    traces = good = pairs_of_traces = 0
    for code in range(1 << len(pairs)):
        h = graph(n, (e for j, e in enumerate(pairs) if code >> j & 1))
        full = universe(h)
        chi = coloring_oracle(h)
        colors = all_modules_minimal(h, chi)
        certified = []
        for u in range(full + 1):
            # The outside vertex c is joined to u, and b sees c only.
            es = list(edges(h)) + [(n, i) for i in vertices(u)] + [(n, n + 1)]
            g = graph(n + 2, es)
            ds = [1 << (n + 1), 1 << n, u, u, full & ~u]
            witness = find_induced(g, FORK, ds)
            pure = module_trace(h, u, full)
            assert pure == (witness is None)
            if pure:
                certified.append(u)
                assert len({colors[i] for i in vertices(u)}) == chi(u)
                # Heredity of the decomposition, including a split of old co-components.
                for dropped in range(n):
                    remainder = full ^ (1 << dropped)
                    assert module_trace(h, u & remainder, remainder)
            traces += 1
        good += len(certified)
        # Two old-neighbour traces at once, with the same original colouring.
        for u, v in combinations(certified, 2):
            palette = set(range(1 + max(chi(u), chi(v), chi(full) - 1)))
            assert palette - {colors[i] for i in vertices(u)}
            assert palette - {colors[i] for i in vertices(v)}
            pairs_of_traces += 1
    assert (traces, good, pairs_of_traces) == (32768, 16568, 138694)
    return dict(traces=traces, fork_free=good, pairs=pairs_of_traces)


def weight(weights, mask):
    return sum(weights[i] for i in vertices(mask))


def closed(g, mask):
    out = mask
    for i in vertices(mask):
        out |= g[i]
    return out


def heaviest_stable(g, weights, mask):
    @lru_cache(None)
    def choose(s):
        if stable(g, s):
            return weight(weights, s), s
        i = next(i for i in vertices(s) if g[i] & s)
        bit = 1 << i
        kept, with_i = choose(s & ~(bit | g[i]))
        return max((kept + weights[i], with_i | bit), choose(s ^ bit))
    return choose(mask)[1]


def run_peel(g, weights, branches=BRANCHES):
    """Use exact local independent weight at b for both triangle-free and higher-clique fixtures."""
    assert all(x > 0 for x in weights)
    target = glue_roots(branches)
    h = len(target)
    residual = universe(g)
    log = []
    whole = weight(weights, residual)
    retained = 0
    worst_ratio = Fraction(1)
    while residual:
        ns = {i: weight(weights, g[i] & residual) for i in vertices(residual)}
        b = max(ns, key=lambda i: ns[i])
        delta = ns[b]
        reserve = heaviest_stable(g, weights, g[b] & residual)
        s = weight(weights, reserve)
        ratio = Fraction(delta, s) if s else Fraction(1)
        worst_ratio = max(worst_ratio, ratio)
        pivot = next((i for i in ns if 4 * h * weights[i] >= s), None)
        if pivot is not None:
            x = 1 << pivot
            y = g[pivot] & residual
            kind = "degree"
        else:
            bad = bits(i for i in ns if i != b and not (reserve >> i & 1)
                          and weight(weights, g[i] & reserve) * (4 * h) > s)
            assert weight(weights, bad) <= 4 * h * delta
            other_neighbours = (g[b] & residual) & ~reserve
            used = 0
            embedding = [b]
            for branch in branches:
                forbidden = closed(g, used) & residual & ~(1 << b)
                assert 2 * weight(weights, forbidden & reserve) <= s
                available = residual & ~(bad | other_neighbours | forbidden)
                ds = [1 << b] + [available & ~(1 << b)] * (len(branch) - 1)
                found = find_induced(g, branch, ds)
                if found is None:
                    x = reserve & available
                    y = bad | other_neighbours | forbidden | (1 << b)
                    tail = residual & ~(x | y)
                    assert stable(g, x)
                    if branch == FORK:
                        kind = "module"
                        assert all(module_trace(g, g[i] & tail, tail) for i in vertices(x))
                    else:
                        kind = "degree"
                        assert all(weighted_alpha(g, [1] * len(g), g[i] & tail) < len(branch) - 2
                                   for i in vertices(x))
                    break
                used |= bits(found[1:])
                embedding.extend(found[1:])
            else:
                assert valid_image(g, target, embedding)
                if branches == BRANCHES:
                    assert find_induced(g, t9(), [used | (1 << b)] * 9)
                return log, "tree"
        assert x and not x & y and not (x | y) & ~residual
        assert weight(weights, x | y) <= 2 * (6 * h + 4) * ratio * weight(weights, x)
        retained |= x
        residual &= ~(x | y)
        log.append((kind, x, y))
    assert 2 * (6 * h + 4) * worst_ratio * weight(weights, retained) >= whole
    return log, "peeled"


def numerical_peels():
    # Cases with many light vertices exercise the second (non-atom) branch.
    m = 120
    spokes = graph(1 + 3 * m, ((u, v) for j in range(m)
                     for u, v in [(0, 1 + j), (1 + j, 1 + m + j), (1 + m + j, 1 + 2 * m + j)]))
    shallow = rooted_tree(2, 9)
    # One fork accessible from b, all of the remaining b-neighbours are leaves.
    one = graph(m + 4, [(0, i) for i in range(1, m + 1)] + [(1, m + 1), (1, m + 2), (m + 1, m + 3)])
    # Add a disjoint rooted star at b to realize the positive branch of the dichotomy.
    both = graph(len(one) + 2, list(edges(one)) + [(2, len(one)), (2, len(one) + 1)])
    # Every possible child sees a true-twin pair in the remainder.
    triangles = graph(1 + 3 * m, [(0, j + 1) for j in range(m)] +
                         [e for j in range(m) for e in combinations((1 + j, 1 + m + j, 1 + 2 * m + j), 2)])
    cases = [(spokes, [1] * len(spokes)), (one, [1] * len(one)), (both, [1] * len(both)),
             (biclique(80, 80), [1] * 160), (shallow, [1] * len(shallow)),
             (triangles, [1] * len(triangles))]
    rng = Random(5823)
    for g in (crown(8), heawood(), shift(9), kneser(8, 3), mycielski(cycle(5))):
        cases.append((g, [rng.randrange(1, 9) for _ in g]))
    outcomes = []
    for g, w in cases:
        log, outcome = run_peel(g, w)
        outcomes.append((outcome, log[0][0] if log else None))
        if outcome == "peeled":
            later = 0
            for kind, x, y in reversed(log):
                if kind == "module":
                    assert all(module_trace(g, g[v] & later, later) for v in vertices(x))
                else:
                    assert all(size(g[v] & later) <= clique_number(g) - 1 for v in vertices(x))
                later |= x
    assert ("peeled", "module") in outcomes and ("tree", None) in outcomes
    assert outcomes[1] == ("peeled", "degree")
    assert outcomes[5] == ("peeled", "module")
    two = graph(m + 7, list(edges(one)) + [(2, m + 4), (2, m + 5), (m + 4, m + 6)])
    assert run_peel(two, [1] * len(two), (FORK, FORK))[1] == "tree"
    return len(outcomes) + 1


def first_missing_branch():
    # At c one asks for two child-centred cherries. The opposite shore of a crown
    # can give at most one private tip to each of any two children.
    m = 6
    h = crown(m)
    u = (1 << m) - 1
    g = graph(2 * m + 2, list(edges(h)) + [(2 * m, i) for i in range(m)]
                 + [(2 * m, 2 * m + 1)])
    branch = graph(8, [(0, 1), (1, 2), (1, 3), (2, 4), (2, 5), (3, 6), (3, 7)])
    ds = [1 << (2 * m + 1), 1 << (2 * m), u, u] + [u << m] * 4
    assert find_induced(g, branch, ds) is None
    assert not module_trace(h, u, universe(h))
    assert all(size(subset) == 1 for subset in range(1, u + 1)
               if module(h, subset, universe(h)))
    return m


def parameter_checks():
    for k in range(2, 21):
        for m in range(2, 10):
            degree_bound = binomial(k + m - 2, k - 1) - 1
            palette = [0, 1]
            for s in range(2, k + 1):
                palette.append(max(degree_bound + 1, palette[-1] + 1))
            assert palette[k] == degree_bound + k - 1
        previous = 232 ** (k - 2) * factorial(k - 2)
        assert 2 * (6 * TREE_ORDER + 4) * previous * (2 * k - 2) == 232 ** (k - 1) * factorial(k - 1)
        assert 1 + 4 * TREE_ORDER * previous <= 2 * (6 * TREE_ORDER + 4) * previous
    assert TREE_ORDER == 9
    return 20


def handle_tests():
    # An entry of the package is a stable set, its type, and the final discarded set
    # is recorded separately. Check the strict forward condition against untouched
    # vertices too, before projecting to the eventual retained union.
    outcomes = {"accumulate": 0, "exhaust": 0, "embed": 0}

    @lru_cache(None)
    def pattern(base, steps):
        if not steps:
            return base
        old = pattern(base, steps - 1)
        return graph(len(old) + 1, [(0, 1)] + [(1 + i, 1 + j) for i, j in edges(old)])

    def certify(g, live, b, base, steps, weights, d, cap):
        h = pattern(base, steps)
        if find_induced(g, h, [1 << b] + [live] * (len(h) - 1)) is not None:
            outcomes["embed"] += 1
            return None
        layer = g[b] & live
        target = weight(weights, layer)
        outside = live & ~(layer | (1 << b))
        if not steps:
            s = heaviest_stable(g, weights, layer)
            slices = [("module" if base == FORK else "degree", s)] if s else []
            y = layer ^ s
        else:
            removed, saved, discarded = 0, [], 0
            while weight(weights, removed) < target:
                u = next((u for u in vertices(layer) if g[u] & outside & ~removed), None)
                if u is None:
                    break
                piece = certify(g, (outside & ~removed) | (1 << u), u, base, steps - 1, weights, d, cap)
                assert piece is not None
                xs, ys = piece
                take = ys
                for _, x in xs:
                    take |= x
                assert take and not take & removed
                saved.extend(xs)
                discarded |= ys
                removed |= take
            if weight(weights, removed) >= target:
                outcomes["accumulate"] += 1
                slices, y = saved, discarded | layer
            else:
                outcomes["exhaust"] += 1
                s = heaviest_stable(g, weights, layer)
                slices, y = [("degree", s)], removed | (layer ^ s)
        x_union = 0
        for _, x in slices:
            assert not x_union & x
            x_union |= x
        assert not x_union & y and not (x_union | y) & ((1 << b) | ~live)
        assert target <= weight(weights, x_union | y) <= (2 ** steps) * d * weight(weights, x_union)
        later = live & ~(x_union | y | (1 << b))
        for kind, x in reversed(slices):
            assert stable(g, x)
            if kind == "module":
                assert all(module_trace(g, g[u] & later, later) for u in vertices(x))
            else:
                assert all(size(g[u] & later) <= cap - 1 for u in vertices(x))
            later |= x
        return slices, y

    rng = Random(2184)
    small = []
    es = list(combinations(range(4), 2))
    for code in range(1 << len(es)):
        small.append(graph(4, (e for j, e in enumerate(es) if code >> j & 1)))
    for _ in range(36):
        small.append(graph(8, (e for e in combinations(range(8), 2) if rng.randrange(3) == 0)))
    small.extend((pattern(FORK, 2), pattern(STAR, 3), path(3), crown(5)))
    calls = 0
    for g in small:
        weights = [1 + rng.randrange(5) for _ in g]
        k = max(2, clique_number(g))
        d = 1 if k == 2 else len(g)
        for b, base, steps in product(range(len(g)), (FORK, STAR), range(3)):
            certify(g, universe(g), b, base, steps, weights, d, k)
            calls += 1
    assert all(outcomes.values())
    for r in (4, 6):
        tree = glue_roots((path(r + 1), path(r + 1), FORK, FORK))
        assert min(max(distance(tree, x, y) for y in range(len(tree))) for x in range(len(tree))) == r
        host = substitute(tree, [graph(2)] * len(tree))
        assert find_induced(host, tree) and find_induced(host, t9())
    assert calls == 3426
    return dict(rooted_tests=calls, outcomes=outcomes)


def marked_handle_tests():
    # Sample a marked-graph instance of each logical case of the lift in
    # Proposition 6. Search for the old tree in the prescribed domain, then
    # check every adjacency of the enlarged tree using the independent oracle.
    rng = Random(2411)
    first = second = 0
    patterns = [graph(4, [(0,1),(0,2),(0,3)]),
                graph(4, [(0,1),(0,2),(2,3)])]
    for _ in range(300):
        g = graph(10,(e for e in combinations(range(10),2) if rng.randrange(10)<3))
        allv = universe(g)
        X = bits(rng.sample(range(10),2))
        M = bits(v for v in vertices(allv^X) if g[v]&X)
        for pat in patterns:
            bigger = graph(1+len(pat), [(0,1)] + [(a+1,b+1) for a,b in edges(pat)])
            for x in vertices(X):
                Y = M & g[x]
                img = find_induced(g,pat,[Y]+[M & ~Y]*(len(pat)-1))
                if img is not None:
                    assert valid_image(g,bigger,[x]+list(img))
                    first += 1
            outside = allv & ~(X|M)
            img = find_induced(g,pat,[X|M]+[outside]*(len(pat)-1))
            if img is not None:
                assert M >> img[0] & 1
                x = next(vertices(X & g[img[0]]))
                assert valid_image(g,bigger,[x]+list(img))
                second += 1
    assert first and second
    return [first, second]


def blowup(g, sizes):
    offset = [0]
    for size in sizes:
        offset.append(offset[-1]+size)
    return graph(offset[-1], ((a,b) for i,j in edges(g)
                                   for a in range(offset[i], offset[i+1])
                                   for b in range(offset[j], offset[j+1])))


def witness(g, c, later, demand):
    # The two private pools of distinct children are stable in a triangle-free graph.
    allowed = later & ~g[c]
    for u,v in combinations(vertices(later & g[c]),2):
        left = allowed & g[u] & ~g[v]
        right = allowed & g[v] & ~g[u]
        for first in combinations(vertices(left), demand):
            compatible = right
            for a in first:
                compatible &= ~g[a]
            other = list(vertices(compatible))
            if len(other) >= demand:
                return (c,u,v) + first + tuple(other[:demand])
    return None


def brute_first(g, rem, demand, memo):
    if rem not in memo:
        sub = rem
        while sub:
            later = rem ^ sub
            if (stable(g,sub) and all(not witness(g,c,later,demand) for c in vertices(sub))
                    and brute_first(g,later,demand,memo)):
                memo[rem] = True
                break
            sub = (sub-1)&rem
        else:
            memo[rem] = False
    return memo[rem]


def many_branches(g, c, later, fan, demand):
    for children in combinations(vertices(g[c] & later),fan):
        if not stable(g,bits(children)):
            continue
        pools = []
        for child in children:
            pool = later & g[child] & ~g[c]
            for other in children:
                if other != child:
                    pool &= ~g[other]
            pools.append(pool)
        if any(bin(pool).count('1')<demand for pool in pools):
            continue
        def choose(i, blocked):
            if i==fan:
                return True
            for group in combinations(vertices(pools[i] & ~blocked),demand):
                chosen = bits(group)
                if stable(g,chosen):
                    for tip in group:
                        chosen |= g[tip]
                    if choose(i+1,blocked | chosen):
                        return True
            return False
        if choose(0,0):
            return True
    return False


def nonbinary_blowups():
    e = [(0,i) for i in (1,2,3)] + [(i,3+i) for i in (1,2,3)]
    hosts = [graph(7,e), graph(7,e+[(4,5)]), graph(7,e+[(1,2)])]
    for seed in range(8):
        rng = Random(391+seed)
        hosts.append(graph(8,(e for e in combinations(range(8),2) if rng.randrange(7)<3)))
    positive = negative = 0
    for g in hosts:
        sizes = [3+(i%2) for i in range(len(g))]
        thick = blowup(g,sizes)
        off = [sum(sizes[:i]) for i in range(len(g))]
        for c in range(len(g)):
            later = universe(g) ^ (1<<c)
            new_later = universe(thick) ^ bits(range(off[c],off[c]+sizes[c]))
            found = many_branches(g,c,later,3,1)
            assert found == many_branches(thick,off[c],new_later,3,3)
            positive += found
            negative += not found
    assert positive and negative
    return [positive, negative]


def maximal_stables(g, within):
    """Bron--Kerbosch on the complement, with a pivot."""
    anti = [within & ~(g[v] | (1 << v)) for v in range(len(g))]
    def visit(chosen, possible, done):
        if not possible:
            if not done:
                yield chosen
            return
        pivot = max(vertices(possible | done), key=lambda v: size(possible & anti[v]))
        for v in vertices(possible & ~anti[pivot]):
            bit = 1 << v
            yield from visit(chosen | bit, possible & anti[v], done & anti[v])
            possible ^= bit
            done |= bit
    yield from visit(0, within, 0)


def branch_shape(g, root, child):
    """Return handle length and multiplicity of a broom leaving the root.

    A simple path is recorded separately since its end is also a one-leaf star.
    None denotes a branch containing a secondary nonterminal child.
    """
    previous, v, length = root, child, 1
    while True:
        children = g[v] & ~(1 << previous)
        if not children:
            return length, 0
        if size(children) >= 2:
            if all(size(g[u]) == 1 for u in vertices(children)):
                return length, size(children)
            return None
        previous, v = v, next(vertices(children))
        length += 1


def template_membership(g):
    degrees = [size(row) for row in g]
    structural = max(degrees) <= 2 or sum(d > 2 for d in degrees) <= 1
    for leaf, degree in enumerate(degrees):
        if degree == 1:
            neighbour = next(vertices(g[leaf]))
            structural |= sum(d - (i == neighbour) > 2 for i, d in enumerate(degrees)) <= 1
    for a, b in edges(g):
        structural |= all(d - (i in (a, b)) <= 2 for i, d in enumerate(degrees))
    published = bool(structural)
    survey = False
    for root, row in enumerate(g):
        branches = [branch_shape(g, root, child) for child in vertices(row)]
        if any(shape is None for shape in branches):
            continue
        published |= (all(length <= (2 if leaves else 3) for length, leaves in branches)
                      or sum(leaves > 0 for length, leaves in branches) <= 1)
        # Delete the one exceptional, arbitrarily long broom. The other
        # branches belong to a radius-two tree or to a uniform two-multibroom.
        for i in range(len(branches)):
            rest = branches[:i] + branches[i + 1:]
            survey |= (all(length <= (1 if leaves else 2) for length, leaves in rest)
                       or all((length == 2 if leaves else length <= 3)
                              for length, leaves in rest))
    return published, survey


def small_tree_census():
    rows = []
    for n in range(1, 10):
        trees = trees_of_order(n)
        missing = [g for g in trees if not template_membership(g)[0]]
        both_missing = [g for g in missing if not template_membership(g)[1]]
        assert len(trees) == (1, 1, 1, 2, 3, 6, 11, 23, 47)[n-1]
        expected = [canonical_tree(T9)] if n == 9 else []
        assert [canonical_tree(g) for g in missing] == expected
        assert [canonical_tree(g) for g in both_missing] == expected
        rows.append(dict(order=n, trees=len(trees), outside_published=len(missing),
                         outside_published_and_survey=len(both_missing)))
    return rows


def three_branch_conflict():
    base = t9()
    base_edges = list(edges(base))
    contacts = [(i, 9 + i) for i in range(9)]
    host = graph(27, base_edges + [(0, 2)] + contacts + [(9+i, 18+i) for i in range(9)]
                 + [(a, 9+b) for a, b in base_edges])
    conflict = audit_shade(host, list(range(18, 27)), list(range(9, 18)), list(range(9)),
                           {i: 9+i for i in range(9)})
    assert conflict == base and k4_free(host) and embed(host, T9) is None
    return dict(host_vertices=len(host), conflict_tree_order=len(conflict))


def feasible(g, demand):
    """Exhaust maximal stable candidates and trim inadmissible roots to a fixed point."""
    assert triangle_free(g)
    remaining = universe(g)
    layers = []
    cached = [[] for _ in g]
    # Stored witnesses are used only after testing containment in the current tail.
    def forbidden(root, later):
        if any(not (needed & ~later) for needed in cached[root]):
            return True
        found = witness(g, root, later, demand)
        if found is None:
            return False
        cached[root].append(bits(found[1:]))
        return True

    while remaining:
        candidates = 0
        for part in maximal_stables(g, remaining):
            candidates += 1
            while part:
                later = remaining ^ part
                bad = bits(v for v in vertices(part) if forbidden(v, later))
                if not bad:
                    break
                part &= ~bad
            if part:
                layers.append(part)
                remaining ^= part
                break
        else:
            return False, layers, candidates, size(remaining)
    tail = 0
    for layer in reversed(layers):
        assert stable(g, layer) and not layer & tail
        assert all(witness(g, c, tail, demand) is None for c in vertices(layer))
        tail |= layer
    assert tail == universe(g)
    return True, layers, 0, 0


def transversal_tests():
    """Check both root choices in the Zykov argument on five four-chromatic components."""
    rng = Random(41251)
    component = mycielski(cycle(5))
    n = len(component)
    counts = {"transversal_root": 0, "component_root": 0}
    for _ in range(120):
        order = list(range(5 * n))
        rng.shuffle(order)
        rank = {v: j for j, v in enumerate(order)}
        fans = []
        for i in range(5):
            eligible = {}
            for v in range(n):
                root = n * i + v
                tips = [n * i + u for u in vertices(component[v]) if rank[n * i + u] > rank[root]]
                if len(tips) >= 2:
                    eligible[root] = tips[:2]
            assert len(eligible) >= 2
            fans.append(eligible)
        root = min((v for group in fans for v in group), key=rank.get)
        selected = [max(fan, key=rank.get) for i, fan in enumerate(fans) if i != root // n]
        assert all(rank[v] > rank[root] for v in selected)
        tuples = []
        for group in range(2):
            choice = [n * i for i in range(5)]
            choice[root // n] = root
            for j, v in enumerate(selected):
                choice[v // n] = v if j // 2 == group else n * (v // n) + (v + 1) % n
            tuples.append(choice)
        left, right = 5 * n, 5 * n + 1
        augmented = list(edges(disjoint([component] * 5)))
        augmented.extend((apex, v) for apex, choice in zip((left, right), tuples) for v in choice)
        host = graph(right + 1, augmented)
        early = rng.randrange(2)
        children = selected[2 * early:2 * early + 2]
        tips = [u for v in children for u in fans[v // n][v]]
        for label, image in (("transversal_root", [left + early] + children + tips),
                             ("component_root", [root, left, right] + selected)):
            assert valid_image(host, rooted_tree(2, 2), image)
            counts[label] += 1
    return counts


def slice_checks():
    tested = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            g = graph(n, (e for i, e in enumerate(pairs) if code >> i & 1))
            if triangle_free(g):
                ok = feasible(g, 1)[0]
                assert ok == brute_first(g, universe(g), 1, {0: True})
                assert ok == feasible(blowup(g, [2] * n), 2)[0]
                tested += 1
    results = {}
    myc = mycielski(cycle(5))
    twice = mycielski(myc)
    for label, g, expected in (
            ("Mycielski_1", myc, True), ("Mycielski_2", twice, True),
            ("Mycielski_3", mycielski(twice), False),
            ("KG_8_3", kneser(8, 3), False), ("shift_9", shift(9), False)):
        ok, layers, candidates, residual = feasible(g, 2)
        assert ok == expected
        results[label] = dict(order=len(g), feasible=ok, residual_order=residual,
                              rejected_maxima_at_failure=candidates)
    return dict(triangle_free_bases=tested, ternary_tests=nonbinary_blowups(),
                binary_decisions=results, zykov_transversals=transversal_tests())


def verify():
    return {
        "threshold_witnesses": threshold_witnesses(),
        "ten_vertex_strip_census": strips_and_census(),
        "small_tree_census": small_tree_census(),
        "conflict_tree": three_branch_conflict(),
        "groetzsch_conflict": groetzsch(),
        "nonprivate_rows": dict(zip((8, 10, 12, 14), row_tests())),
        "book_profiles": {d: schedule_tests(d) for d in range(3)},
        "fork_modules": local_exhaustion(),
        "weighted_examples": numerical_peels(),
        "crown_shore_size": first_missing_branch(),
        "largest_cap_in_recurrence_check": parameter_checks(),
        "weighted_handles": handle_tests(),
        "marked_handle_tests": marked_handle_tests(),
        "ordered_slices": slice_checks()
    }


def write_summary(path, summary):
    with NamedTemporaryFile(mode="w", dir=path.parent, delete=False, encoding="ascii") as f:
        try:
            json.dump(summary, f, indent=2, sort_keys=True)
            f.write("\n")
            os.chmod(f.name, 0o644)
        except BaseException:
            os.unlink(f.name)
            raise
    os.replace(f.name, path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="emit results without writing a file")
    args = parser.parse_args()
    results = verify()
    if args.json:
        print(json.dumps(results, sort_keys=True))
    else:
        output = Path(__file__).resolve().parents[1] / "verification_summary.json"
        summary = {"constructions": results}
        sibling = Path(__file__).with_name("verify_rup_certificates.py")
        if sibling.is_file():
            data = subprocess.check_output([sys.executable, "-B", "-W", "error", str(sibling)])
            summary["rup_certificates"] = json.loads(data)
        write_summary(output, summary)
        print("Wrote verification_summary.json")
