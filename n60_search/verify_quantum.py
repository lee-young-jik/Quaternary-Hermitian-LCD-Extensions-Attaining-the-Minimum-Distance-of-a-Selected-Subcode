"""Verify classical witnesses and construct commuting Alice–Bob Pauli checks."""
import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "certificates"))
from verify_profile_paper_results_2026_11_17 import M, dagger, gram, mm, rank


def hermitian_dual(generator, n):
    # Row-reduce the conjugated defining equations, then solve for pivot values.
    equations = [[M[x][x] for x in row] for row in generator]
    pivots = []
    for j in range(n):
        height = len(pivots)
        pivot = next((i for i in range(height, len(equations)) if equations[i][j]), None)
        if pivot is None:
            continue
        equations[height], equations[pivot] = equations[pivot], equations[height]
        a = equations[height][j]
        row = [M[M[a][a]][x] for x in equations[height]]
        equations[height] = row
        for i, other in enumerate(equations):
            if i != height and other[j]:
                equations[i] = [x ^ M[other[j]][y] for x, y in zip(other, row)]
        pivots.append(j)
        if len(pivots) == len(generator):
            break
    dual = []
    for j in range(n):
        if j in pivots:
            continue
        vector = [0] * n
        vector[j] = 1
        for i, pivot in enumerate(pivots):
            vector[pivot] = equations[i][j]
        dual.append(vector)
    assert len(dual) == n - len(generator) and rank(dual) == len(dual)
    if dual:
        assert all(not any(row) for row in mm(dual, dagger(generator)))
    return dual


def pauli(row):
    x = sum((a & 1) << i for i, a in enumerate(row))
    z = sum((a >> 1) << i for i, a in enumerate(row))
    return x, z


def symplectic(a, b):
    return ((a[0] & b[1]) ^ (a[1] & b[0])).bit_count() & 1


def xor(a, b):
    return a[0] ^ b[0], a[1] ^ b[1]


def stabilizers(dual, n):
    remaining = [pauli([M[a][x] for x in row]) for row in dual for a in (1, 2)]
    output = []
    for j in range(len(dual)):
        first = remaining.pop(0)
        partner = next(i for i, row in enumerate(remaining) if symplectic(first, row))
        second = remaining.pop(partner)
        for i, row in enumerate(remaining):
            if symplectic(row, second):
                row = xor(row, first)
            if symplectic(row, first):
                row = xor(row, second)
            remaining[i] = row
        bob = 1 << (n + j)
        output.extend([(first[0] | bob, first[1]), (second[0], second[1] | bob)])
    assert not remaining
    assert all(not symplectic(a, b) for a, b in itertools.combinations(output, 2))
    # The receiver parts form the X/Z basis, which also proves row independence.
    for i, (x, z) in enumerate(output):
        assert (x >> n, z >> n) == ((1 << (i//2), 0) if i % 2 == 0 else (0, 1 << (i//2)))
    return [[format(x, "x"), format(z, "x")] for x, z in output]


def distance(generator):
    contributions = [[pauli([M[a][x] for x in row]) for a in range(4)] for row in generator]
    words = [(0, 0)]
    for row in contributions:
        words = [xor(w, scalar) for w in words for scalar in row]
    assert len(set(words)) == len(words)
    return min((x | z).bit_count() for x, z in words[1:])


def main():
    rows = json.loads((HERE / "results.json").read_text())
    assert {(r["n"], r["k"]) for r in rows} == {(n, k) for k in range(1, 7) for n in range(k, 61)}
    assert len(rows) == 345
    output = []
    for r in rows:
        n, k, d = r["n"], r["k"], r["distance"]
        generator = r["generator"]
        assert len(generator) == k and all(len(row) == n for row in generator)
        assert rank(generator) == rank(gram(generator)) == k
        assert distance(generator) == d and r["ebits"] == n-k
        dual = hermitian_dual(generator, n)
        checks = stabilizers(dual, n)
        assert len(checks) == 2 * (n-k)
        output.append(dict(parameters=[n, k, d, n-k], stabilizers=checks))
    certificate = dict(
        convention="Each stabilizer is [X mask, Z mask] in hexadecimal. Bit 0 is the first "
                   "Alice qubit. The first n positions are Alice, and the last c are Bob. "
                   "Set both bits for Y; each generator has positive phase in its Hermitian Pauli form.",
        codes=output,
    )
    (HERE / "quantum_checks.json").write_text(json.dumps(certificate, separators=(",", ":")) + "\n")
    print(f"Verified {len(output)} distances, Hermitian Gram ranks, and commuting quantum check sets.")


if __name__ == "__main__":
    main()
