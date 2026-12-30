#!/usr/bin/env python3
"""Exact finite checks of restricted sumsets. Standard Python 3.10 or later.

The finite checks are independent of the proof of the asymptotic theorem.
Use no sampling, files, network access or third-party packages.
"""
from collections import Counter
from itertools import combinations, product
from math import prod


def groups(limit):
    """All invariant-factor decompositions of order at most limit."""
    def parts(n, previous):
        if n == 1:
            yield ()
        for d in range(2, n + 1):
            if n % d == 0 and d % previous == 0:
                for rest in parts(n // d, d):
                    yield (d,) + rest
    for n in range(1, limit + 1):
        yield from parts(n, 1)


def direct(moduli):
    """Coordinate sums of unordered pairs, with a fresh palette for each set."""
    points = list(product(*(range(m) for m in moduli)))
    index = {x: i for i, x in enumerate(points)}
    n = len(points)
    edge = {(i, j): index[tuple((a + b) % m for a, b, m in
                                 zip(points[i], points[j], moduli))]
            for i, j in combinations(range(n), 2)}
    result = []
    for mask in range(1 << n):
        a = [i for i in range(n) if mask & (1 << i)]
        result.append(sum(1 << c for c in {edge[e] for e in combinations(a, 2)}))
    return result, Counter(edge.values())


def addition_table(moduli):
    """Independent mixed-radix arithmetic on the integer indices."""
    def add(i, j):
        out, stride = 0, 1
        for m in reversed(moduli):
            out += ((i % m + j % m) % m) * stride
            i, j, stride = i // m, j // m, stride * m
        return out
    n = prod(moduli)
    return [[add(x, y) for y in range(n)] for x in range(n)]


def recursive(table):
    """Adjoin one vertex and use precisely its edges to the old set."""
    result = [0] * (1 << len(table))
    for mask in range(1, len(result)):
        v = mask.bit_length() - 1
        old = mask ^ (1 << v)
        out = result[old]
        while old:
            bit = old & -old
            out |= 1 << table[v][bit.bit_length() - 1]
            old ^= bit
        result[mask] = out
    return result


def distances_bits(n, palettes):
    """Breadth-first search over exact unions, implemented as bit-set images.

    Bit T in states means target T is reached. For a palette P the image
    moves every bit T to T | P, so overlap stays legal. The empty palette
    allows padding shorter covers. A fixed point certifies unreachability.
    """
    width = 1 << n
    universe = (1 << width) - 1
    # Positions with coordinate b equal to zero, in runs of length b.
    masks = {1 << i: universe // (1 + (1 << (1 << i))) for i in range(n)}
    states = 1
    dist = [-1] * width
    dist[0] = 0
    k = 0
    while True:
        nxt = states
        for p in palettes:
            moved = states
            while p:
                b = p & -p
                lower = moved & masks[b]
                moved = (moved ^ lower) | (lower << b)
                p ^= b
            nxt |= moved
        new = nxt ^ states
        if not new:
            return dist
        k += 1
        while new:
            b = new & -new
            dist[b.bit_length() - 1] = k
            new ^= b
        states = nxt


def transform(values, sign):
    """Subset zeta transform for +1, subset Möbius transform for -1."""
    out = list(values)
    step = 1
    while step < len(out):
        for start in range(0, len(out), 2 * step):
            for j in range(start, start + step):
                out[j + step] += sign * out[j]
        step *= 2
    return out


def distances_counts(n, palettes, omega):
    """Count ordered k-tuples with each union by exact Möbius inversion."""
    flag = [int(s in palettes) for s in range(1 << n)]
    inside = transform(flag, 1)
    dist = [-1] * (1 << n)
    # A pair realizes each singleton in omega. The empty family handles U=0.
    for k in range(omega.bit_count() + 1):
        exact = transform([x ** k for x in inside], -1)
        assert min(exact) >= 0 and sum(exact) == len(palettes) ** k
        for s, count in enumerate(exact):
            if count and dist[s] < 0:
                dist[s] = k
        if dist.count(-1) == (1 << n) - (1 << omega.bit_count()):
            break
    return dist


def sign_moment(table):
    """Fourth moment of the signed addition matrix including its diagonal.

    E(S) = n times the sum of squares of the correlations with all translates.
    For a difference d != 0 a correlation has mean square n, plus an extra n
    if the reversed ordered pair has the same difference. The equality checked
    here is stronger than the upper bound used in the formal proof.
    """
    n = len(table)
    two_torsion = sum(table[x][x] == 0 for x in range(n))
    total = 0
    for row in table:
        translated = [0] * (1 << n)
        for s in range(1, 1 << n):
            b = s & -s
            translated[s] = translated[s ^ b] | (1 << row[b.bit_length() - 1])
        total += n * sum((n - 2 * (s ^ v).bit_count()) ** 2
                         for s, v in enumerate(translated))
    assert total == (1 << n) * n * n * (2 * n + two_torsion - 2)
    assert total <= (1 << n) * 3 * n ** 3
    return total // (1 << n)


def check(moduli):
    table = addition_table(moduli)
    n = len(table)
    d, freq = direct(moduli)
    d2 = recursive(table)
    assert d == d2
    omega = d[-1]
    binary = all(x == 2 for x in moduli)
    assert omega == (1 << n) - 1 - int(binary)
    assert set(freq) == {x for x in range(n) if (omega >> x) & 1}
    for z in range(n):
        assert 2 * freq[z] == n - sum(table[x][x] == z for x in range(n))
        if freq[z]:
            assert 4 * freq[z] >= n
    dist = distances_bits(n, set(d))
    alt = distances_counts(n, set(d2), omega)
    assert dist == alt
    assert all((k >= 0) == ((s | omega) == omega) for s, k in enumerate(dist))
    assert all(s == 0 or k == -1 or 1 <= k <= s.bit_count()
               for s, k in enumerate(dist))
    assert all(dist[x] <= 1 for x in d)
    assert dist.count(-1) == (1 << (n - 1)) * int(binary)
    assert all(dist[1 << z] == 1 for z in freq)
    mean = sign_moment(table)
    hist = Counter(dist)
    return ("x".join(map(str, moduli)) or "1", n, omega.bit_count(), len(set(d)),
            hist[-1], max(dist), " ".join(str(hist[k]) for k in range(max(dist) + 1)),
            mean)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled, without -O.")
    print("factors\tN\tattainable\tpalettes\timpossible\tmax_finite_tau\tcounts_from_tau_0\tmean_energy")
    for moduli in groups(16):
        print(*check(moduli), sep="\t", flush=True)


if __name__ == "__main__":
    main()
