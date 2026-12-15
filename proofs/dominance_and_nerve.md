# Strategies that are not strictly dominated: a contractible nerve

## Setting and claim

Fix a finite game and one player. Let each pure strategy $i$ of that player have payoff vector $v_i$, indexed by the finite set of joint pure profiles of the opponents. A mixed strategy $\sigma$ has payoff vector $\sum_i\sigma_iv_i$. Following Nash (1951, p. 292), a mixed strategy $s'$ strictly dominates $s$ when it pays strictly more against every opposing profile. Strict dominance against all joint pure profiles is equivalent to strict dominance against all product mixtures of the opponents, by averaging.

Nash (1951, p. 293) writes: "One can prove a few properties of the set of undominated strategies. It is simply connected and is formed by the union of some collection of faces of the strategy simplex." He gives no proof.

The result below proves both properties for his strict notion of dominance: the set is a union of faces, and it is contractible, hence in particular connected and simply connected.

## 1. Characterization by joint beliefs

The mixed payoff vectors form the convex hull $\mathcal H$ of the $v_i$. A mixed vector $v$ is not strictly dominated exactly when $\mathcal H$ is disjoint from $v$ plus the open positive orthant. Weak separation of those two convex sets yields a nonzero linear functional $\lambda$ with $\lambda\cdot x\le\lambda\cdot y$ for all $x\in\mathcal H$ and all $y$ in the translated orthant. Its coordinates are nonnegative, because the orthant is unbounded in every positive direction. Its infimum on the translated open orthant equals its value at $v$. Normalize the functional to a probability vector $b$. Then $v$ maximizes expected payoff at $b$. Conversely, a strictly better vector would improve at any $b$, since $b$ is nonnegative and nonzero.

The distribution $b$ is over **joint** opposing profiles. It can be dependent. Let $C_i$ be the closed convex set (a polytope) of beliefs $b$ in the simplex $\Delta$ of joint opposing profiles at which pure strategy $i$ is optimal. These polytopes cover $\Delta$, since every belief has a best pure reply. A mixed strategy is optimal at $b$ exactly when every pure strategy in its support is optimal at $b$. Hence:

**The mixed strategies that are not strictly dominated form the union $K$ of the faces $\Delta(S)$ of the player's mixed simplex over the supports $S$ with $\bigcap_{i\in S}C_i\neq\emptyset$.**

This union is a simplicial complex: it is the geometric realization, inside the mixed simplex, of the nerve of the family of nonempty sets $C_i$. The set of strategies that are not strictly dominated therefore does not merely have the homotopy type of the nerve; it is the nerve.

The qualification "strictly" matters. Under weak dominance the characterization fails: a best reply to a belief that does not have full support can be weakly dominated. For example, if one pure strategy pays $(1,0)$ and another pays $(1,1)$ against two opposing actions, the first is a best reply to the belief concentrated on the first opposing action but is weakly dominated by the second.

## 2. Contractibility

The sets $C_i$ are closed, convex and cover the convex set $\Delta$. By the nerve theorem for finite closed convex covers, the nerve is homotopy equivalent to $\Delta$, hence contractible. Here is a direct argument.

1. Omit empty $C_i$. Choose a common small radius $h>0$ so that the open $h$-neighborhoods of the $C_i$ relative to the simplex preserve all empty intersections. For each subfamily with empty intersection, the continuous maximum of the corresponding distances is strictly positive at every point (the $C_i$ are closed) and so has a strictly positive minimum on the compact simplex. There are finitely many subfamilies.
2. Map each belief $b$ to $f(b)\in K$ using weights proportional to $\max(0,h-\operatorname{dist}(b,C_i))$. The cover ensures a positive denominator. The active indices have common intersection by construction, so $f(b)$ lies in a face of $K$. The map $f$ is continuous.
3. On the barycentric subdivision of $K$, map the center of each nonempty face $\sigma$ to a witness belief in $\bigcap_{i\in\sigma}C_i$. Extend linearly on each chain to obtain $g:K\to\Delta$. On a chain $\sigma_0\subset\dots\subset\sigma_k$ the image belongs to every $C_i$ for $i\in\sigma_0$ by convexity, since each witness of a larger face lies in the intersection over the smaller one.
4. On that chain, the identity and $f\circ g$ both lie in the closed star of $\sigma_0$, the subcomplex consisting of faces whose union with $\sigma_0$ is a face. For the identity this holds because the chain lies in $\sigma_k\supseteq\sigma_0$. For $f\circ g$, the indices in $\sigma_0$ have distance zero, so they are active and the support of $f(g(x))$ includes $\sigma_0$. That star contracts by straight lines to the center of $\sigma_0$. Stars assigned to subchains lie inside the chain's assigned star, because the smallest face of a subchain contains $\sigma_0$. Induct over chain dimensions to homotope the two maps there. On each chain times an interval the boundary maps are already defined, and coning the boundary to the star center extends them continuously. Finite gluing gives a homotopy from the identity of $K$ to $f\circ g$.
5. Since $g$ lands in the convex belief simplex, $g$ is homotopic to a constant map, so $f\circ g$ contracts to a point. The identity therefore contracts, and $K$ is contractible.

## 3. Remark

The supporting belief in Section 1 may be correlated even when the opponents choose independently. The accompanying note gives an example in which a strategy survives strict dominance only because of a correlated belief, while leaving it gains, against every independent opposing profile, an amount that can be made arbitrarily close to the full payoff range.

## Reference

- Nash, J. F. (1951). Non-cooperative games. Annals of Mathematics 54(2), 286-295. https://doi.org/10.2307/1969529
