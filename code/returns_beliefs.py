"""Reproduce the finite arithmetic of the returns-and-beliefs example. Run with Python 3."""
from fractions import Fraction as F
from itertools import product

ACTIONS = (-1, 0, 1)
COST = {-1: 2, 0: 0, 1: 1}
CENTER = (F(0), F(1), F(0))


def rank(rows):
    """Exact rational row reduction with one pivot per independent row."""
    matrix = [list(map(F, row)) for row in rows]
    pivots = 0
    for j in range(len(matrix[0])):
        i = next((k for k in range(pivots, len(matrix)) if matrix[k][j]), None)
        if i is None:
            continue
        matrix[pivots], matrix[i] = matrix[i], matrix[pivots]
        row = matrix[pivots]
        row = [v / row[j] for v in row]
        matrix[pivots] = row
        for k in range(pivots + 1, len(matrix)):
            a = matrix[k][j]
            matrix[k] = [v - a * w for v, w in zip(matrix[k], row)]
        pivots += 1
    return pivots


def apply(matrix, q):
    return tuple(sum(x * y for x, y in zip(row, q)) for row in matrix)


def tv(p, q):
    return sum(abs(x - y) for x, y in zip(p, q)) * F(1, 2)


def check():
    if not __debug__:
        raise RuntimeError("Do not run with optimization. Assertions must be enabled.")
    # Rows are own actions and columns are opponent actions for both matrices.
    row, col = tuple(
        tuple(tuple(sign * 3 * a * b - COST[a] for b in ACTIONS) for a in ACTIONS)
        for sign in (1, -1)
    )
    for i, j in product(range(3), repeat=2):
        assert row[i][j] + col[j][i] == -COST[ACTIONS[i]] - COST[ACTIONS[j]]
        assert row[1][j] == col[1][i] == 0
        assert (row[i][j] + col[j][i] == 0) == (i == j == 1)
    print("All nine outcomes pass the sum identity and the zero-action guarantee.")

    for name, matrix, best in (("Row", row, (-1, 0, 1)), ("Column", col, (1, 0, -1))):
        for target, rewards in zip(best, zip(*matrix)):
            assert rewards.count(max(rewards)) == 1
            assert ACTIONS[rewards.index(max(rewards))] == target
        stacked = matrix + ((1, 1, 1),)
        assert rank(stacked) == 2
        assert apply(stacked, (1, -2, 1)) == (0, 0, 0, 0)
        returns = apply(matrix, CENTER)
        assert returns == (-2, 0, -1)
        for k in range(1001):
            t = F(k, 1000)
            q = (t / 2, 1 - t, t / 2)
            assert min(q) >= 0 and sum(q) == 1
            assert apply(matrix, q) == returns
            assert tv(q, CENTER) == t
        print(name, "has strict replies", best, "against", ACTIONS)
        print("  Augmented rank 2 of 3. Null direction (1, -2, 1).")
        print("  1001 exact grid checks pass for returns (-2, 0, -1) and TV = t.")

    # Two binary opponents. Each row pays the indicator for a different opponent.
    binary = ((0, 0, 1, 1), (0, 1, 0, 1), (1, 1, 1, 1))
    assert rank(binary) == 3
    diagonal = (F(1, 2), 0, 0, F(1, 2))
    off = (0, F(1, 2), F(1, 2), 0)
    assert apply(binary, diagonal) == apply(binary, off) == (F(1, 2), F(1, 2), 1)
    assert tv(diagonal, off) == 1
    print("Binary-opponents example has rank 3 of 4 and disjoint equal-return laws.")


if __name__ == "__main__":
    check()
