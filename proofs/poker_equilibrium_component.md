# Which poker equilibrium is unique?

## Result and scope

Nash (1951, pp. 293-294) distinguishes mixed strategies from the action frequencies they induce, and for his three-person poker example he gives four nontrivial opening probabilities and describes a unique equilibrium point. The distinction matters for interpreting that statement.

Under independent fair cards, the behavior he reports has a **29-dimensional family of full mixed-plan representations with 640 vertices**. The family is an isolated connected component of the Nash equilibrium set. Within the entire product of the best-response faces at that behavior, every equilibrium has those same four opening probabilities. This last statement includes the boundary of the product.

The result answers three distinct questions.

| Question | Conclusion |
| --- | --- |
| Is the full contingent-plan distribution unique? | No. Its equilibrium family at the reported behavior has dimension 29. |
| Is the mixed distribution unique after deleting instructions made unreachable by the player's own earlier opening? | No. One free parameter remains in seat II. |
| Is the behavior unique? | Yes throughout the product of the identified best-response faces. Global uniqueness across all other faces is not decided by this argument. |

The dimension depends on how complete plans are recorded. Nash explicitly works with behavior parameters. The multiplicity of plan distributions alone therefore supplies no counterexample to uniqueness of his reported behavior.

## 1. Game, cards and complete plans

Three seats I, II and III ante two chips each. Each receives a high or low card. The model assigns probability $1/8$ to each triple of cards (independent fair draws); a finite deck sampled without replacement would require separate calculations.

The seats may open for two chips in order. If all pass, each ante is returned. An opening gives each of the other seats one chance to call for two chips in cyclic order. The highest cards among entrants share the pot equally. Thus a player receives its share of the pot less its ante and any additional chips paid.

Use four public situations for each seat, with an action specified separately for each rank.

| Event | Situation |
| --- | --- |
| 0 | The seat can open because all earlier seats passed. |
| 1 | The seat acts immediately after an opening. |
| 2 | The seat acts last after an opening and a fold. |
| 3 | The seat acts last after an opening and a call. |

The seat and event determine the public history. Bit $2j+r$ of a plan records the action in event $j$ on rank $r$, with low $r=0$ and high $r=1$. A one denotes opening or calling, and a zero denotes passing or folding. There are $2^8=256$ plans per seat. A mixed plan is sampled independently by each seat before the deal.

Let $P(l,u)$ designate the plan that opens on low with bit $l$ and on high with bit $u$, always calls high and always folds low. Its mask is $168+l+2u$. The four free opening probabilities are

| Variable | Action given an opportunity to open |
| --- | --- |
| $a$ | I opens high |
| $d$ | II opens high |
| $e$ | II opens low |
| $h$ | III opens low |

(In the accompanying note these are written $A$, $D$, $L$ and $H$.) Seat I passes low, seat III opens high, high cards call and low cards fold. Write the reported values with a star.

$$
a_*=\frac{21-\sqrt{321}}{10},\qquad
d_*=\frac{5-2a_*}{5+a_*},\qquad
e_*=\frac{4a_*-1}{5+a_*},\qquad
h_*=\frac{5a_*+1}{4}.
$$

They satisfy $0<a_*,h_*<1$, $0<e_*<d_*$ and $d_*+e_*<1$.

## 2. An exact best-response certificate

Consider the following class masses for the opening plans $P(l,u)$. The two arguments are always in low, high order.

| Seat | $P(0,0)$ | $P(1,0)$ | $P(0,1)$ | $P(1,1)$ |
| --- | --- | --- | --- | --- |
| I | $1-a_*$ | 0 | $a_*$ | 0 |
| II | $1-d_*-e_*+t$ | $e_*-t$ | $d_*-t$ | $t$ |
| III | 0 | 0 | $1-h_*$ | $h_*$ |

Here $0\le t\le e_*$. Seat II can correlate its instructions for opening on low and high. A single deal consults at most one such instruction. The same is true against any deviation by either opponent, since the other calling instructions in these representatives are fixed. Thus changing $t$ leaves all players' expected payoffs against any unilateral deviation unchanged.

At $t=e_*/2$, the function **classes** in `poker_plan_fibers.py` checks every pure deviation for each player using arithmetic in $\mathbb Q(\sqrt{321})$. For seat $i$ and pure plan $k$, it computes

$$
L_i(k)=u_i(\sigma)-u_i(k,\sigma_{-i}).
$$

Each value is a sum over the eight deals and the opponents' plan weights. All 768 losses are nonnegative. Linearity then excludes profitable mixed deviations.

| Seat | Pure plans with zero loss | Strictly positive losses | Zero-loss class sizes in table order |
| --- | ---: | ---: | --- |
| I | 9 | 247 | $1,0,8,0$ |
| II | 25 | 231 | $1,4,4,16$ |
| III | 2 | 254 | $0,0,1,1$ |

The sizes have a direct explanation. I can never call on a rank on which I already opened. On high-opening plans the three high-call bits are therefore arbitrary, giving eight representatives. For II, the response to an opening by I can arise before II has had a chance to open. Only the two last-response bits per rank become irrelevant upon specifying an opening on that rank. This gives $1,4,4,16$ possibilities. III has no later decision after its opening opportunity.

The function **normal** restores the standard calls only in these unreachable situations. The function **certify_equivalence** checks each noncanonical zero-loss plan against its canonical representative using all eight card deals and all relevant pure choices of both opponents. For fixed cards each opponent has only four relevant bits, giving $16^2$ pairs. There are $9+25+2-(2+4+2)=28$ noncanonical plans. All $28\cdot8\cdot16^2=57{,}344$ comparisons preserve the entire payoff vector. The events removed by this operation also leave the realized action history unchanged.

## 3. Dimension and vertices

Let $S_i$ be the zero-loss plans of seat $i$ and $F=\prod_i\Delta(S_i)$ the product of their simplex faces. Define $K\subset F$ by fixing the opening marginals to $a_*,d_*,e_*,h_*$. Every member of $K$ is an equilibrium. The preceding equivalences preserve all unilateral deviation payoffs, and all the plans played have zero loss.

For each seat the affine constraints are normalization and the indicated opening marginals. In the full plan coordinates the three constraint matrices have ranks $2,3,2$, verified by **fiber**. For example, II has a column $(1,u,l)$ for every mask with opening bits $(l,u)$. Choosing $t=e_*/2$ and distributing each positive class mass uniformly over that class gives a point strictly positive in every allowed coordinate. Hence the dimensions are exact.

$$
\dim K=(9-2)+(25-3)+(2-2)=7+22+0=29.
$$

At a vertex each positive class must place its entire mass on one plan. Otherwise a small transfer within that class gives a segment through the point. In seat II an interior $t$ also gives a segment, obtained by varying $t$ on the selected representatives. At each endpoint the three positive classes have linearly independent constraint columns, so each choice of one representative per positive class gives a vertex. Their independence is checked directly in **fiber**. (Equivalently, the vertices of the seat-II factor are its basic feasible solutions: at most three positive coordinates from distinct classes; dropping class $P(1,1)$ gives $t=0$, dropping $P(1,0)$ gives $t=e_*$, while dropping $P(0,1)$ or $P(0,0)$ would need $t=d_*>e_*$ or $t=d_*+e_*-1<0$.)

| Seat | Vertex count |
| --- | ---: |
| I | $1\cdot8=8$ |
| II at $t=0$ | $1\cdot4\cdot4=16$ |
| II at $t=e_*$ | $1\cdot4\cdot16=64$ |
| III | $1\cdot1=1$ |

The product therefore has $8(16+64)\cdot1=640$ vertices. After grouping masks by their canonical representatives only $t$ varies. Passing further to the four behavior probabilities identifies the whole family with one point.

## 4. All equilibria in the product of the best-response faces

Allow $a,d,e,h$ to vary throughout $[0,1]^4$. The actions encoded by $F$ permit this entire cube. In particular any two opening probabilities in seat II can be implemented by independently drawing the two instructions. The expected payoff is additive in those two instructions because only one card rank is dealt.

Let $A,D,E,H$ be eight times the expected gains from changing a single relevant opening instruction from pass to open, keeping all other instructions fixed. The four coordinates correspond in order to $a,d,e,h$. (Here $A,D,E,H$ denote gains, not the paper's probability letters.) Averaging over deals gives

$$
\begin{aligned}
A &= 5-8h+(2h-1)d+(6h-7)e,\\
D &= 5-8h+(2h-1)a,\\
E &= -4+4h+(6-2h)a,\\
H &= -8+(8-4a)d+8a-4ae.
\end{aligned}
$$

The function **reduced** verifies each equation from the payoff routine at all 16 pure corners, for a total of 64 checks. Realizations with independent opening bits extend the formulas by multiaffinity. Correlating II's two instructions leaves those formulas unchanged by mutual exclusivity of the two ranks.

Any full equilibrium in $F$ must be an equilibrium against deviations within $F$. For each coordinate, a positive gain forces probability one and a negative gain forces probability zero. An interior probability requires a zero gain. The following steps rule out every boundary of the cube using only those necessary conditions.

### Step 1. The third seat satisfies $1/2<h<1$

Suppose $h\le 1/2$. Then $D\ge4-6h>0$, so $d=1$. Now $H=4a(1-e)\ge0$. Since $h<1$, this requires $a=0$ or $e=1$. If $e=1$, substituting $d=e=1$ gives $A=-3$, forcing $a=0$ as well. With $a=0$, one has $E=-4+4h<0$, so $e=0$. But then $A=4-6h>0$, contradicting $a=0$.

If $h=1$, then $D=-3+a<0$, so $d=0$. This gives $A=-3-e<0$, hence $a=0$ and $H=-8<0$, contradicting $h=1$. Thus $1/2<h<1$ and $H=0$.

### Step 2. The first seat satisfies $0<a<1$

If $a=0$, then $E=-4+4h<0$ forces $e=0$, and $H=0$ forces $d=1$. The inequality $A=4-6h\le0$ requires $h\ge2/3$. The inequality $D=5-8h\ge0$ requires $h\le5/8$. They cannot hold together.

If $a=1$, then $E=2+2h>0$ forces $e=1$. The equality $H=0$ then forces $d=1$, giving $A=-3<0$. This contradicts $a=1$. Hence $0<a<1$ and $A=0$.

### Step 3. Both second-seat coordinates are interior

The equality $H=0$ yields

$$
d=\frac{2-2a+ae}{2-a}.
$$

If $e=1$, this gives $d=1$ and $A=-3$, contradicting $A=0$. Therefore $e<1$. Since $0<a<1$, the formula now gives $0<d<1$ and hence $D=0$.

Suppose $e=0$. Then $0=A-D=(2h-1)(d-a)$. Since $h>1/2$, we obtain $d=a$. Substitution into $H=0$ gives $a^2-4a+2=0$, whose only root in $(0,1)$ is $2-\sqrt2>1/2$. Now $E>-2+5a>0$, contradicting $e=0$. Consequently $0<e<1$ and $E=0$.

### Step 4. The interior solution

All four gains vanish. Adding $D$ and $E$ gives $1-4h+5a=0$. Substitution into $2D=0$ gives $5a^2-21a+6=0$. Only $a_*$ is in $(0,1)$, giving $h=h_*$. The remaining equations $A=H=0$ are linear in $d,e$. At this root their coefficient determinant is

$$
(2h-1)(-4a)-(6h-7)(8-4a)=4(5+a)>0.
$$

The unique solution is $d=d_*$ and $e=e_*$. The exact arithmetic in **reduced** verifies the four zero gains, this determinant and rank four for the full Jacobian. In the given coordinate order its determinant equals $8(5+a_*)\sqrt{321}$, obtained by permuting rows to $A,H,D,E$ and columns to $d,e,a,h$. Both permutations are even.

Every full equilibrium in $F$ must therefore belong to $K$. The best-response certificate in Section 2 proves the reverse inclusion. In particular,

$$
\operatorname{NE}\cap F=K.
$$

## 5. Isolation in the full normal form

At every point of $K$, each pure plan outside $S_i$ earns strictly less than a fixed representative in $S_i$. The finite checks at $t=e_*/2$ apply throughout $K$ by the equivalences in Section 2. These comparisons are strict inequalities between continuous functions of the opponents' distributions. Since $K$ is compact, they hold on an open neighborhood of $K$ relative to the full product of strategy simplices.

In that neighborhood any equilibrium must use only plans in $S_i$, since a strictly inferior plan cannot receive positive equilibrium weight. It therefore lies in $F$, where Section 4 proves it belongs to $K$. This isolates $K$ from any other equilibria. The set $K$ is compact and convex, hence closed and connected. It is also relatively open in the equilibrium set by isolation. It follows that $K$ is an entire connected component.

## 6. What is not decided

The boundary argument exhausts the cube of behavior probabilities represented in $F$. A separate argument would be required to exclude equilibria whose supports include plans outside $F$. In particular, the strict losses against this family do not establish global dominance against arbitrary opponents. Whether the game has equilibria with other behavior is therefore not decided here.

## Reproduction

Run the following command in the folder that contains `poker_plan_fibers.py` and `poker_solo_equilibrium.py`.

~~~text
python3 -I poker_plan_fibers.py
~~~

Both files use the Python standard library. The script checks the finite plan comparisons, affine ranks, vertex bases, pure-corner equations, algebraic solution and Jacobian rank. The full boundary exclusion and the connected-component conclusion are the written deductions above.

## Reference

- Nash, J. F. (1951). Non-cooperative games. Annals of Mathematics 54(2), 286-295. https://doi.org/10.2307/1969529
