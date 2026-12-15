# The smallest unavoidable jump on the majority path

## Question and scope

Give a forecaster full knowledge of every payoff, allow arbitrary tie breaking, and permit discontinuities of any kind. Require the forecaster to report one independent mixed equilibrium for each game on the following path. How far apart must some of those predictions be when the payoff tables are arbitrarily close?

The requirement to give one forecast for every game is an extra task assigned to the forecaster. **Nash's definition of solvability matters here.** This path includes games that are unsolvable in his sense. His existence theorem supplies at least one equilibrium for each game. It does not supply a unique prediction. The result below quantifies the consequences of choosing from the equilibrium sets. It leaves the existence theorem intact.

## Games and distances

There are $n=2m\ge2$ players. Each chooses A or B. Write $t\in[-1,1]$ for the game parameter. A player earns

$$
 (1-|t|)\,\mathbf 1\{\text{matches the majority of the other players}\}
 + |t|\,\mathbf 1\{\text{chooses the favored action}\}.
$$

A is favored at positive $t$, B at negative $t$. At zero the second term vanishes. The opponents number $2m-1$, so their majority is always strict. Each payoff lies in $[0,1]$. Entries of the table are continuous, piecewise affine functions of $t$ with slopes of absolute value at most one. The largest change in a payoff entry between $t$ and $s$ is at most $|t-s|$.

Let $A^n$ and $B^n$ denote the two unanimous outcomes. The favored unanimous outcome is a strict equilibrium paying one to all players. Both are strict equilibria for $|t|<1/2$. Substituting one player's action from one into the other creates a lone dissenter who would gain strictly from rejoining the rest. Accordingly the full equilibrium set fails interchangeability, condition (5) of Nash (1951, p. 290), throughout this open interval. A strict equilibrium exists in each of these unsolvable games.

Let $P_t$ be any assignment of one product equilibrium law to each $t$, with probabilities $p_i(t)$ of A. No regularity or symmetry of the assignment is imposed. For two laws on the $2^n$ pure outcomes define

$$
 d(P,Q)=\frac12\sum_x|P(x)-Q(x)|=\max_E|P(E)-Q(E)|.
$$

This total variation distance is the largest difference in the probabilities assigned to an event. For a point mass at a pure outcome $x$, it equals $1-P(x)$ when compared with $P$.

We distinguish two ways to measure sensitivity, always using points in $[-1,1]$.

* **Distance from the prediction at the reference game.** Set $J(P)=\sup_t\limsup_{s\to t,\ s\ne t}d(P_s,P_t)$.
* **Distance between any two nearby predictions.** Set

$$
 \Omega(P)=\sup_t\lim_{\delta\downarrow0}
 \sup_{\substack{|s-t|<\delta\\ |u-t|<\delta}} d(P_s,P_u).
$$

The second limit exists by monotonicity. Always $\Omega(P)\ge J(P)$.

## Sharp conclusions

Write $b_n=1-2^{-n}$.

1. Every assignment satisfies $J(P)\ge b_n$. There is exactly one minimizing assignment of product laws. Choose unanimous B below zero, independent fair coins at zero and unanimous A above zero.
2. Every assignment satisfies $\Omega(P)>b_n$. The infimum is $b_n$, approached by a family of assignments. No assignment attains it.
3. If $J(P)<1$, there is a game on the path where every player earns exactly $1/2$ in the chosen equilibrium, even though a strict equilibrium gives everyone one. In particular, any exact rule guaranteeing average payoff strictly above $1/2$ at every game has $J(P)=1$.

For ten players the first bound is $1023/1024$. Under the second measure every exact assignment makes some predictions differ by more than this amount at arbitrarily close games. This refers to probabilities of events in the joint outcome space. A single player's probabilities need not move as far.

## Step 1. A gap next to unanimity

Consider $t<0$. We prove that every equilibrium other than unanimous B assigns $B^n$ probability strictly below $2^{-n}$. The gap below $2^{-n}$ can be chosen uniformly near each fixed negative $t$.

Write $F_i$ for the probability of at least $m$ A choices among player $i$'s opponents. The payoff advantage of A over B is

$$
 D_i=(1-|t|)(2F_i-1)+t.
$$

For $t<-1/2$ this is at most $1-2|t|<0$, so B is strictly dominant and unanimous B is the only equilibrium.

If some $p_i=1$, then $P_t(B^n)=0$. Otherwise suppose the equilibrium differs from unanimous B. Choose a player $i$ with maximal $p_i>0$. This player mixes, so $D_i=0$. At $t=-1$ this is impossible. Otherwise it requires $F_i>1/2$, hence at least $m$ opponents have positive probabilities of A.

For another player $j$, let $X$ count A choices among the $n-2$ other players excluding $i,j$. Independence gives

$$
 F_j-F_i=(p_i-p_j)\Pr(X=m-1).
$$

At least $m-1$ of those $n-2$ players have positive probabilities of A, and every one has positive probability of B. Thus $\Pr(X=m-1)>0$, also when $m=1$. If $p_j<p_i$, then $D_j>D_i=0$, forcing $p_j=1$, a contradiction. All probabilities must be equal to a common interior $p$.

Put $F(p)=\Pr(\mathrm{Binomial}(n-1,p)\ge m)$. This is a continuous strictly increasing function with $F(1/2)=1/2$. For instance, coupling the draws by independent uniforms gives monotonicity, with a strictly positive chance of a majority switch between any two distinct probabilities. Indifference gives

$$
 F(p)=\frac{1-t/(1-|t|)}2>\frac12.
$$

Therefore $p>1/2$ and $P_t(B^n)=(1-p)^n<2^{-n}$. For any fixed $t_0<0$, choose $a>0$ small enough that $t\le-a$ nearby and $a<1/2$. When all players mix, $F(p)\ge(1+a)/2$, so $p\ge F^{-1}((1+a)/2)>1/2$. This supplies a uniform gap in a neighborhood of $t_0$. An equilibrium with a sure A already has zero probability of $B^n$. Interchanging A and B gives the same separation from unanimous A near every positive parameter.

## Step 2. Minimum distance from the reference game

At $-1$ only unanimous B is possible. If the assignment ever departs from unanimous B at a negative parameter, the set of negative parameters where it chooses unanimous B is a nonempty proper subset of the connected interval $[-1,0)$. It has a relative boundary point $t_0<0$. At that point one can approach from parameters of the other type, regardless of which type was assigned at $t_0$. By Step 1, the distances from unanimity along those comparisons are uniformly greater than $b_n$ near $t_0$. Hence $J(P)>b_n$. The positive side gives the same conclusion for departures from unanimous A.

Otherwise the assignment is unanimous B at all negative parameters and unanimous A at all positive ones. Write $q_i=p_i(0)$. Then

$$
 J(P)=1-\min\!\left\{\prod_i q_i,\ \prod_i(1-q_i)\right\}
 \ \ge\ 1-\sqrt{\prod_i q_i(1-q_i)}
 \ \ge\ 1-2^{-n}.
$$

Equality requires $q_i=1/2$ for all $i$. Independent fair coins form an equilibrium at zero, since each action matches the opponents' majority with probability $1/2$. This proves the sharp bound and uniqueness of the minimizing assignment. In the maximum distance between individual probabilities the same argument gives a sharp bound of $1/2$. In Step 1 a sure A has distance one from unanimous B and the interior alternative has distance $p>1/2$.

## Step 3. Pairwise oscillation

Any departure on either open side gives $\Omega(P)\ge J(P)>b_n$. With no such departure, arbitrarily close negative and positive parameters give disjoint point masses, so $\Omega(P)=1$.

For sharpness, take $0<h<1/2$. Use unanimous B for $t<-h$, unanimous A for $t>h$, and the symmetric independent mixture with probability

$$
 p(t)=F^{-1}\!\left(\frac{1-t/(1-|t|)}{2}\right)
 \quad\text{for } -h\le t\le h.
$$

This is an equilibrium throughout the middle by indifference. The middle branch is continuous and $p(h)=1-p(-h)$. The only jumps occur at the two endpoints of this branch. The pairwise oscillation there is $1-(1-p(-h))^n$, tending to $b_n$ as $h$ decreases to zero. This proves the infimum.

## Step 4. What avoiding a complete jump costs

Suppose $J(P)<1$. If there is an off-center departure as in Step 2, consider its boundary point on the negative side, with the roles of A and B reversed if necessary. If the assignment at the boundary is the alternative to unanimous B, it must put positive probability on $B^n$, since otherwise its distance from unanimous B would equal one along the approaching sequence. If the assignment at the boundary is unanimous B, nearby alternative assignments along a sequence must eventually put positive probability on $B^n$ for the same reason. Step 1 shows that such an alternative has all players mixing strictly between A and B.

With no off-center departure, $J(P)<1$ forces positive probabilities for both unanimous outcomes at zero. Again all players mix strictly. Against any fixed opponents the two pure-action payoffs of a player sum to one in this family. Indifference therefore gives every player payoff $1/2$ at the identified game. At every equilibrium each player obtains at least $1/2$, since the better of two numbers summing to one is at least that large.

The minimizing assignment of Step 2 attains this worst payoff. Choosing the favored unanimous outcome at every nonzero parameter and either unanimous outcome at zero achieves payoff one everywhere with $J(P)=1$. Even assigning equal probabilities to all players at any given game is consistent with both examples.

## Interpretation

The argument operates separately at each payoff table. It grants the forecaster freedom to choose among exact equilibria. The conclusion is an unavoidable jump for any such choice across this path. A set of all equilibria remains a legitimate object throughout. In a population interpretation, stable average play over time within a given game places no restriction on the change between games measured here. No inference about a flaw in Nash's proof of existence follows from this sensitivity bound.

The program `majority_path.py` checks, in exact arithmetic for $n=2,4,6,10$, the indifference identities used in Steps 1 and 3 on a rational grid and the inequality $\min\{\prod q_i,\prod(1-q_i)\}\le2^{-n}$ of Step 2, with equality only at fair coins, for all $q_i\in\{0,1/4,1/2,3/4,1\}$; it prints the value $1-2^{-n}$. These are finite checks; the general statement rests on the proof above.

## Reference

- Nash, J. F. (1951). Non-cooperative games. Annals of Mathematics 54(2), 286-295. https://doi.org/10.2307/1969529
