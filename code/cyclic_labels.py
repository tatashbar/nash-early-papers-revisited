"""Exact checks for the cyclic-labels example. Zero denotes Safe, and labels run from 1 to k.
Python 3.9 or later, standard library only. The argument in the note (Section 8.5) proves
the general mixed-equilibrium claim and limiting result.
"""
from fractions import Fraction as Q


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check_game(k):
    d = k + 1
    c, theta = 1 - Q(1, k), 1 - Q(1, 2*k)
    check(Q(1, k) < c < theta < 1, "parameters")
    # M is the denominator of each posterior. Each joint subjective
    # probability is the same numerator divided by d*M.
    M = 2*k*d
    common = int((1-theta)*M/d)
    bonus = int(theta*M)
    safe = int(c*M)
    check(common > 0 and d*common + bonus == M, "posterior weights")
    check(Q(common, M) == (1-theta)/d and Q(bonus, M) == theta, "exact kernel")
    check(Q(safe, M) == c, "integer payoff")
    targets = (list(range(d)), [0, k] + list(range(1, k)))
    # For a used Row label j, support propagates through Column j
    # to Row j-1, covering all labels. Their required masses exceed 1.
    j, seen = 1, set()
    while j not in seen:
        seen.add(j)
        j = targets[1][j]
    check(j == 1 and seen == set(range(1, d)) and k*c > 1, "support cycle")
    values = []
    for target in targets:
        check(sorted(target) == list(range(d)), "permutation")
        averaged = [0]*d
        chosen = [0]*d
        # Payoffs scaled by k. At every actual state the unique subjective
        # optimum is what the player chooses after observing their own type.
        total = 0
        after_switch = [0]*d
        for own in range(d):
            posterior = [common]*d
            posterior[target[own]] += bonus
            check(sum(posterior) == M and min(posterior) > 0, "full support")
            scores = [safe] + [posterior[target[j]] for j in range(1, d)]
            check(scores[own] == max(scores) and scores.count(scores[own]) == 1,
                  "strict subjective reply")
            chosen[own] += 1
            for other in range(d):
                averaged[other] += posterior[other]
                total += k-1 if own == 0 else k*int(other == target[own])
            # Summed over every possible opposing type, Safe pays d*(k-1)
            # in scaled units. Each label gets k in just one of the d states.
            after_switch[0] += d*(k-1)
            for j in range(1, d):
                after_switch[j] += k
        check(chosen == [1]*d and averaged == [M]*d, "actual and mean marginals")
        check(target[0] == 0 and 0 not in target[1:] and c > 0, "Safe strict")
        actual = Q(total, k*d*d)
        best = Q(max(after_switch), k*d*d)
        check(best == c and actual == c/d + Q(k, d*d), "realized payoffs")
        values.append(best-actual)
    # At (1,1) Row puts its extra mass on the state and Column does not.
    check(targets[0][1] == 1 and targets[1][1] != 1 and bonus > 0, "priors differ")
    result = Q(k*k-k-1, d*d)
    check(values == [result, result] and 0 < 1-result < Q(3, k), "limiting formula")
    print(f"k={k}, states={d*d}, probability of (Safe,Safe)={Q(1,d*d)}, "
          f"gain per player={result}")
    return result


if __name__ == "__main__":
    for n in (3, 4, 7, 10, 100, 1000):
        gain = check_game(n)
    check(gain > Q(997, 1000), "numerical lower bound")
    print("All exact checks passed.")
