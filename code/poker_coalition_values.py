"""Verify distinct optimal strategies under the Nash-Shapley §11 coalition rules.

Run with Python 3.9 or later. All returns are net chips with ante=bet=2.
The code verifies the two upper certificates against every outside plan.
It also verifies the matching outside lower bound against all 65,536
opposing plan pairs. Decisions after the outsider folds are observable in
play even though they do not affect the two sides’ total payoffs.
"""
from fractions import Fraction
from itertools import product

DEALS = tuple(product((0, 1), repeat=3))


def payoff(player, plan, pair):
    """Expected payoff as a fraction, eight equally probable deals."""
    tables = pair[:player] + (plan,) + pair[player:]
    total = 0
    for cards in DEALS:
        def action(seat, node):
            return (tables[seat] >> (2 * node + cards[seat])) & 1

        for opener in (0, 1, 2):
            if action(opener, 0):
                break
        else:
            continue
        next_seat, last = (opener + 1) % 3, (opener + 2) % 3
        active = [opener]
        call = action(next_seat, 1)
        if call:
            active.append(next_seat)
        if action(last, 2 + call):
            active.append(last)
        highest = max(cards[i] for i in active)
        winners = [i for i in active if cards[i] == highest]
        pot = 6 + 2 * len(active)
        assert pot % len(winners) == 0
        total -= 2 + 2 * (player in active)
        if player in winners:
            total += pot // len(winners)
    return Fraction(total, 8)



def history(cards, plans):
    def bet(seat, node):
        return (plans[seat] >> (2*node + cards[seat])) & 1
    for first in range(3):
        if bet(first, 0):
            break
    else:
        return "PPP"
    call = bet((first + 1) % 3, 1)
    return "P"*first + "B" + "PB"[call] + "PB"[bet((first + 2) % 3, 2+call)]


def check(player, same, outside, coalition, joint_slot, witness):
    # Add a call on Low only in the final position after an outsider fold.
    changed = []
    for weight, pair in coalition:
        other = list(pair)
        assert not (other[joint_slot] & 16)
        other[joint_slot] |= 16
        changed.append((weight, tuple(other)))
    def result(plan, joint):
        return sum(w*payoff(player, plan, pair) for w, pair in joint)/sum(w for w, pair in joint)
    for plan in range(256):
        assert result(plan, coalition) == result(plan, changed) <= same
    scale = sum(w for w, plan in outside)
    for pair in product(range(256), repeat=2):
        assert sum(w*payoff(player,plan,pair) for w,plan in outside) >= scale*same
    print(f"Sole opponent {player+1}, exact value {same}. Both coalition variants certified.")
    old_pair = coalition[0][1]
    new_pair = changed[0][1]
    mask = outside[0][1]
    seq = [history(witness, z[:player]+(mask,)+z[player:]) for z in (old_pair,new_pair)]
    assert seq[0][:-1] == seq[1][:-1] and seq[0][-1]=='P' and seq[1][-1]=='B'
    print('Deal', ''.join('LH'[r] for r in witness), 'can yield', seq[0], 'or', seq[1])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not disable assertions.")
    # Each mask is a sequence of 4 bit pairs. Each pair lists Low then
    # High bets. From least significant to most significant, these
    # choices describe opening, calling first, calling last after a
    # fold, and calling last after a call. Weights are relative.
    check(0, Fraction(-1,6), [(2,170),(1,168)],
          [(1,(170,170)),(2,(170,171))], 0, (0,0,1))
    check(1, Fraction(-5,44), [(7,170),(3,169),(1,168)],
          [(6,(170,170)),(3,(168,170)),(13,(168,171))], 1, (1,0,0))
    check(2, Fraction(1,32), [(4,170),(2,171),(1,174),(1,175)],
          [(3,(170,171)),(1,(168,171))], 0, (0,1,0))

