"""Exact checks for the private-records example, using the standard library."""
from fractions import Fraction as F
from itertools import product
from collections import Counter


def check(b):
    if not b:
        raise ArithmeticError("record check failed")


def worlds(k):
    p = F(1, k)
    laws = []
    for ones in (1, k - 1):
        q = F(ones, k)
        word = tuple(int(i < ones) for i in range(k))
        # At each date the selected person is uniform. Average over residues.
        joint = Counter((j == r, word[r]) for j, r in product(range(k), repeat=2))
        for a, b in product((0, 1), repeat=2):
            check(F(joint[a, b], k*k) == (p if a else 1-p)*(q if b else 1-q))
        # A private record reveals the letter at just the learner's own slot.
        # Every residue repeats unaltered in every subsequent cycle.
        for slot in range(k):
            patterns = Counter(tuple(word[(r+phase) % k] if r == slot else None
                                     for r in range(k)) for phase in range(k))
            check(len(patterns) == 2)
            check(all(F(count, k) == (q if pattern[slot] else 1-q)
                      for pattern, count in patterns.items()))
        laws.append((1-q, q))
        safe = p
        gain = max(safe, q) - ((1-p)*safe + p*q)
        check(gain == (0 if ones == 1 else (1-p)*(1-2*p)))
    low, high = laws
    bayes = sum(min(a,b) for a,b in zip(low, high))/2
    check(bayes == low[1] == high[0] == p)
    print(f"k={k}, private minimax classification error={bayes}, high-world gain={gain}")


def all_records(k):
    # Each mask identifies the set of residues that are observed.
    words = list(product((0, 1), repeat=k))
    count = 0
    for mask in words:
        m = k - sum(mask)
        groups = {}
        for w in words:
            key = tuple(bit for bit,seen in zip(w,mask) if seen)
            groups.setdefault(key, set()).add(F(sum(w), k))
        for key, possible in groups.items():
            check(possible == {F(sum(key)+j, k) for j in range(m+1)})
            check((max(possible)-min(possible))/2 == F(m, 2*k))
            check((len(possible) == 1) == (m == 0))
            count += 1
    check(count == 3**k)
    return count


if __name__ == "__main__":
    for size in (3, 4, 5, 8, 10, 32, 100):
        worlds(size)
    print("Periodic private records checked:", sum(all_records(k) for k in range(1,9)))
    print("All exact checks passed.")
