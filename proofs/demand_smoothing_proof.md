# One product maximum, every possible limiting split

**Result.** Two people divide one unit. They face exactly the same rule. For each possible demand by the other person, each has just one best demand. The joint criterion Nash maximizes also has just one maximizer for sufficiently small uncertainty. Even so, the set of pure equilibrium payoffs approaches the entire segment from (0,1) to (1,0) in Hausdorff distance. One fixed smooth rule, with a single parameter controlling the uncertainty, works for every division.

**Why this matters.** Finding the best pair of demands under a joint objective gives one equilibrium. Unilateral optimization can yield others far away. A single best reply to each possible demand does not prevent two best-reply curves from meeting many times.

**What this tests.** In the smoothed demand game of Nash (1953), disagreement pays zero after normalization. A pair of demands succeeds with probability $h(x,y)$, and the expected payoffs are $xh$ and $yh$. Nash maximizes $xyh$ and argues that a suitably regular smoothing singles out this point.

The example rules out interpreting regularity as infinite differentiability, symmetry, strict decrease outside the feasible set, separate log-concavity and rapid decay, even taken together. Stronger conditions on derivative ratios can exclude it. It leaves intact the weaker claim about which outcome persists under **every** admissible smoothing. None of this challenges the finite-game existence theorem.

## The statement

The original feasible set is the nonnegative unit triangle. The demands themselves can be any nonnegative real numbers. For $k>0$ let $h_k(x,y)=\exp[-kF(x,y)]$. Use the same function $F$ for every $k$. Then the following can hold simultaneously.

1. $h_k$ is symmetric and infinitely differentiable. It is one on the feasible set and strictly between zero and one beyond it. Increasing either demand strictly reduces success outside the triangle. At any fixed positive distance or more beyond the triangle, success goes to zero uniformly as $k$ increases.
2. Each pure demand has a unique best reply. The criterion $xyh_k$ has a unique global maximum for all sufficiently large $k$, which approaches the equal split.
3. For each point of the entire unit-sum segment $\{(u,1-u):0\le u\le1\}$ and every positive tolerance, **every sufficiently large** $k$ admits a pure equilibrium whose expected payoffs lie within that tolerance of the point. Conversely all pure equilibrium payoffs approach the segment uniformly. Thus the sets of pure equilibrium payoff pairs converge to that segment in Hausdorff distance.

The probability depends on how demands are divided as well as on their sum. A probability depending only on $x+y$ would have identical partial derivatives, forcing equality at any interior differentiable equilibrium.

## One explicit rule

Let $f(t)=\exp(t-1/t)$ and $g(t)=\exp(t-1/t^2)$ for $t>0$. Set both equal to zero for $t\le0$. Enumerate the dyadic fractions $a_n$ strictly between one half and one, first by increasing reduced denominator $2^{m_n}$, then by increasing numerator. Start with $3/4,5/8,7/8,9/16,\ldots$, at $n=1$. Put

$$
 w_n=2^{-n}\exp(-2^{4m_n}/4096),\qquad
 D_a(x,y)=f(8(x-a))\,f(8(y-(1-a))).
$$

Write $s=x+y-1$ and set

$$
 F(x,y)=g(s)+\sum_{n\ge1} w_n\{D_{a_n}(x,y)+D_{a_n}(y,x)\}.
$$

Each added term is positive only when both demands exceed the corresponding target shares. This leaves success on the entire feasible triangle unchanged. Each target appears with its mirror image, so the rule treats both people identically.

## Proof

### 1. Smoothness and best replies

Both functions and every derivative vanish at zero from the right, since exponential decay dominates all powers of $1/t$. On every compact set, each fixed order of partial derivatives of the translated products is bounded uniformly over all target shares. The weights are summable, so the series can be differentiated term by term at every order.

For $t>0$ both functions are strictly increasing and strictly convex. Indeed,

$$
 f''/f=1+(2t^2-2t+1)/t^4,\quad
 g''/g=1+(4t^3-6t^2+4)/t^6.
$$

Both numerators in parentheses are positive. The second reaches its minimum of two at one for positive $t$. Hence $f$, $f'$, $g$ and $g'$ are nonnegative and nondecreasing on the whole line, and $F$ is convex in each coordinate when the other is fixed. Its partial derivatives are strictly positive for $s>0$ because of $g$. In particular $h_k\le \exp[-k g(s)]$, a uniform tail bound away from the feasible set.

For positive demands the log payoffs are $\log x-kF$ and $\log y-kF$. Each is strictly concave in the player's own demand on $(0,\infty)$, tends to minus infinity as that demand goes to zero or infinity, and yields just one best reply. Zero itself is suboptimal, since it pays zero while every positive demand pays a positive amount. The conditions for pure equilibrium are exactly

$$
 kxF_x=1,\qquad kyF_y=1. \tag{1}
$$

No such point has $s\le0$, where the derivatives of $F$ vanish. (On the line $s=0$, if $y>1-a$ then $x<a$, so every term of $F_x$ vanishes; the same holds for $F_y$.) By strict concavity, these equations are sufficient for global unilateral optimality: at a solution of (1) each demand is a best reply among all nonnegative demands, not only a stationary point.

### 2. Every equilibrium comes close to a successful division

At an equilibrium $s>0$, so at least one demand exceeds one half. Then (1) and $F_x,F_y\ge g'(s)$ give $k g'(s)\le2$. Since $g'$ is strictly increasing on $s>0$, this forces $s\to0$ uniformly over all pure equilibria as $k\to\infty$.

In an active term $D_a$, each excess demand is at most $s$. Dividing the term by its derivative with respect to either demand gives at most $8s^2$, since $f(t)/f'(t)=1/(1+1/t^2)$. Likewise $g(s)/g'(s)\le s^3/2$. Sum the bounds and use the derivative corresponding to the larger demand in (1). This gives

$$
 0\le kF\le 2\max(8s^2,s^3/2)\longrightarrow0.
$$

Thus $h_k\to1$ uniformly at equilibrium. The payoffs and the demands have identical limit points, all on the unit-sum segment.

### 3. An equilibrium near every fixed target

Fix $a=a_j>1/2$, $b=1-a$, and a finite $R>\sqrt{a/b}$. For $1\le r\le R$, consider $x=a+rv$, $y=b+v$. For every $k>0$ choose $v=v_k(r)>0$ to satisfy the first equation of (1). This is possible uniquely. The left side starts at zero, strictly increases to infinity with $v$ because of $g'$, and all the remaining derivative terms are nondecreasing along this ray, being products of the nondecreasing functions $f$ and $f'$ at arguments that increase with $v$. The root varies continuously in $r$ and tends to zero uniformly as $k$ grows, since $x\ge a$ and $s\ge2v$.

The fixed target's term dominates both partial derivatives on these rays for small $v$. The exponential factor in that term is

$$
 \exp\{8(r+1)v-(1+1/r)/(8v)\}.
$$

Its partial derivatives multiply that factor by $8[1+1/(8rv)^2]$ and $8[1+1/(8v)^2]$, respectively. The base derivative $g'((r+1)v)$ is bounded by a polynomial in $1/v$ times $\exp[-c/v^2]$ for a positive constant $c$ depending on $R$. It is negligible by comparison.

The finitely many earlier terms are inactive for sufficiently small $v$. Every mirror term $D_{a'}(y,x)$ needs $y>a'>1/2$, so all mirror terms, including the mirror of the fixed target, are inactive once $v<a-1/2$. Any later active target, denoted $a'$, must satisfy $a-v<a'<a+rv$, hence $|a'-a|<Rv$. Because $a'$ is a different dyadic fraction of level $m\ge m_j$, its distance is at least $2^{-m}$. Thus $2^{4m}>1/(Rv)^4$, and the total contribution to either derivative from all later terms is bounded by a constant times $\exp[-1/(4096R^4v^4)]$, using the compact derivative bounds and $\sum 2^{-n}=1$. This too is negligible, uniformly for $r\in[1,R]$.

Consequently, along the roots of the first equation,

$$
 \frac{y F_y}{x F_x}\ \longrightarrow\ \frac{b}{a}\,r^2
$$

uniformly. The limiting ratio is below one at $r=1$ and above one at $r=R$. For every sufficiently large $k$, continuity supplies an intermediate $r$ where it is exactly one. Both equations of (1) hold there, so by step 1 this point is a pure equilibrium. Since the limit is strictly increasing in $r$, every such crossing tends to $\sqrt{a/b}$, and the equilibrium tends to $(a,b)$. Symmetry gives the reverse division.

The targets and their reflections are dense in the unit-sum segment. For any tolerance, cover the segment by finitely many target neighborhoods of half that tolerance. Once all these finitely many targets have an equilibrium payoff within half the tolerance, the triangle inequality gives the assertion for every division, including the endpoints and center. Step 2 proves the reverse inclusion in the limit. Together these two facts are convergence in Hausdorff distance of the set of pure equilibrium payoff pairs to the segment, along every sequence of $k$ tending to infinity.

### 4. The joint maximum is still unique

The maximum of $xyh_k$ exists because this positive criterion vanishes at zero demands and decays at infinity. It is at least $1/4$ at $(1/2,1/2)$. No point with $s<0$ can match that value. At any nonnegative $s$ capable of matching it,

$$
 k g(s)\le 2\log(1+s)
$$

by $xy\le(1+s)^2/4$. Hence such $s$ tends uniformly to zero as $k$ grows: the function $g(s)/s$ is increasing on $s>0$, because the derivative of $s-1/s^2-\log s$ is $(s^3-s^2+2)/s^3>0$, and $kg(s)\le2\log(1+s)\le2s$ gives $g(s)/s\le2/k$. In particular $k\le 2\log(1+s)\exp(1/s^2-s)$ if $s>0$.

Fix such a sum. First retain only the pairs of extra terms active at the midpoint $x=y=(1+s)/2$. Each retained pair must satisfy $2^{-m_n}\le a_n-1/2<s/2$. Along the entire line segment of fixed sum, the absolute value of the second derivative of their combined weighted penalty is consequently bounded by $C\exp[-1/(256s^4)]$ for a constant $C$ independent of small $s$. Multiplying this by the above bound on $k$ still gives a quantity going to zero. Meanwhile the second derivative of $\log x+\log(1+s-x)$ is at most $-2/(1+s)^2$, uniformly bounded away from zero. The base term $g(s)$ is constant on the line.

The restricted log criterion is therefore symmetric and strictly concave along the line for large $k$. It has a unique maximum at its midpoint. Restoring the omitted terms can only reduce the criterion away from the midpoint and leaves its midpoint value unchanged. The conclusion holds also at $s=0$. Thus every global maximizer lies on the diagonal. There $F(t,t)$ is convex because the factors in the products are convex, nonnegative and nondecreasing, and the base is $g(2t-1)$. The function $2\log t-kF(t,t)$ is strictly concave, giving uniqueness. The bound on $s$ gives convergence to the equal split. Since $F_x=F_y$ on the diagonal, the derivative of $2\log t-kF(t,t)$ is $2/t-2kF_x(t,t)$, so the maximizer is also the symmetric pure equilibrium.

## Interpretation and related work

A single family permits many limiting equilibria. This does **not** show that any unequal division is unavoidable across all families. In fact, deleting every added term leaves just $F=g(s)$. Then $F_x=F_y$, so (1) forces equal demands. This comparison is why the distinction between a possible limit and a necessary limit matters.

Rachmilevitch (2025) shows that limits of smoothed demand games can be the Nash solution or the whole frontier, depending on the perturbation. Duman and Trockel (2025) show that stability results analogous to Nash's hold for every generalized Nash solution. The construction above deliberately allows the ratio of partial derivatives to vary near the frontier. No priority is claimed.

## Numerical illustration

The program `extra/demand_frontier_check.py` (saved output `extra/demand_frontier_check.txt`) evaluates the function above through dyadic level six in floating point. It computes points satisfying both equations of (1) near seven target divisions at three values of $k$ ($\log k=500,1500,5000$) and tests 50,442 unilateral grid deviations. It is an illustration only and proves nothing. For example, at $\log k=1500$ the computed expected payoffs near a three-to-one split are approximately (0.7502252, 0.2501301). For finite $k$ the demands may sum to more than one, because Nash's smoothed game allows some success beyond the original boundary. The effect becomes visible only at very large $k$.

At levels seven and above the omitted weights include the factor $\exp(-128^4/4096)$ or smaller. On the tested square $[0,1.2]^2$, each paired product and its first derivatives are bounded by $\exp(30)$ using monotonicity of $f,f'$ up to 9.6. The omitted contributions to $kF,kF_x,kF_y$ are therefore at most $\exp(-60506)$ for the tested values of $k$. The bound controls truncation. The numerical calculations also incur floating point errors.

The program `demand_smoothing_illustration.py` tests a simpler finite construction (base $f$ instead of $g$, six equally weighted targets) and is not used in this proof.

The general result follows from the proof above and has not been peer reviewed.

## References

- Duman, P. and Trockel, W. (2025). Nash smoothing on the test bench: H_alpha-essential equilibria. International Game Theory Review 27(1), article 2450012. https://doi.org/10.1142/S0219198924500129
- Nash, J. F. (1953). Two-person cooperative games. Econometrica 21(1), 128-140. https://doi.org/10.2307/1906951
- Rachmilevitch, S. (2025). Nash's demand game and resource-allocation. International Journal of Game Theory 54(1), article 18. https://doi.org/10.1007/s00182-025-00941-7
