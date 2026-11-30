# Finite-exponent layouts of the regular tree

Let $T_3$ be the infinite 3-regular tree. With the edge-span and cut profiles of Huang, Hume, Kelly and Lam, for fixed $1\le p<\infty$ we obtain

$$
\operatorname{bw}_{T_3}^p(r)\asymp_p
\begin{cases}r\log(1+r)&p=1,\\ r&p>1,\end{cases}
\qquad
\operatorname{cw}_{T_3}^p(r)\asymp_p r^{1/p}\log(1+r).
$$

These are the profiles asked for in Questions 4.6 and 4.7. For an ordering of the vertices by consecutive integer ranks, the bandwidth cost is the $\ell^p$ norm of the vector of absolute rank differences over unoriented edges. The cutwidth cost is the $\ell^p$ norm of the vector of edge counts crossing the cuts between consecutive ranks. Each cost is minimized over orderings, and its profile takes the maximum over subgraphs with at most $r$ vertices. Small $r$ does not affect the asymptotic statements. [Definitions and questions](https://arxiv.org/html/2312.07105v3#S4)

The cutwidth formula follows from Chung’s minimum-linear-arrangement result, the authors’ cutwidth upper bound and Hölder’s inequality. For bandwidth when $p>1$, the lower bound is also a consequence of the tree-ball Poincaré estimate of Hume, Mackay and Tessera applied to the rank function. The proofs below give the geometric-series upper bound and direct counting arguments for both lower bounds. [Hume, Mackay and Tessera, Theorem 10.1 and its proof](https://people.maths.bris.ac.uk/~jm13806/pdf/Poincare-sep.pdf#page=37) · [Juvan and Mohar on finite-graph optimal linear labelings](https://doi.org/10.1016/0166-218X(92)90229-4)

## Upper bounds from balanced separators

A finite tree on $s$ vertices has a vertex whose deletion leaves every component with at most $s/2$ vertices. Starting from any vertex, move into a component of size greater than $s/2$ whenever one exists. Each move strictly decreases the size of the next possible such component, so the procedure stops.

Place the chosen vertex first and concatenate recursively constructed orders of the components. In a forest concatenate the layouts of its trees. A subproblem with $s$ vertices contributes at most three newly exposed edges, each spanning at most $s$ ranks. At recursion depth $d$, the subproblem sizes sum to at most $n$, and each is at most $n/2^d$, where $n$ is the size of the original forest. Every edge is newly exposed exactly once. For $p>1$ the sum of the $p$th powers of all spans is at most

$$
3n^p\sum_{d\ge0}2^{-d(p-1)}.
$$

For $p=1$ the sum is at most $3n(1+\lfloor\log_2 n\rfloor)$. Each cut meets at most three newly exposed edges at every level, because at most one of the disjoint subproblem blocks can straddle it. Thus every cut has size at most $3(1+\lfloor\log_2 n\rfloor)$, giving the required cutwidth upper bound. The authors also obtain this cutwidth bound from their Proposition 1.8.

## Lower bounds from binary trees

Take a complete binary tree with $N=2^{h+1}-1$ vertices and any ordering $\pi$. Write $\ell_e$ for the absolute rank difference along edge $e$. For each vertex $u$, let $S_u$ be its descendant subtree, including $u$, and let $s_u=|S_u|$. Distinct integer ranks imply

$$
\sum_{v\in S_u}|\pi(v)-\pi(u)|\ge (s_u^2-1)/4.
$$

Indeed, at most two vertices occur at each positive distance from the rank of $u$, and $s_u$ is odd. If $e$ is directed from a parent to its child $w$ inside $S_u$, exactly $s_w$ paths from $u$ to its descendants use $e$. The triangle inequality supplies the upper bound $\sum_{e\subset S_u}s_w\ell_e$ for the same sum.

For $p=1$, divide these inequalities by $s_u$ and sum over all non-leaf $u$. Their lower bounds sum to $\Omega(Nh)$: each of the $h$ internal levels contributes $\Omega(N)$. The coefficient of any $\ell_e$ in the upper bound is at most $s_w\sum_u 1/s_u<1$, where $u$ runs over the strict ancestors of $w$. This follows from $s_{\rm parent}=2s_{\rm child}+1$. Hence $\sum_e\ell_e\gtrsim N\log N$ for every ordering. The minimum linear arrangement of complete binary trees is a classical result of Chung. [Chung’s solution to Cahit’s problem](https://doi.org/10.1137/1020084)

For $p>1$, apply only the root inequality. Let $p'=p/(p-1)$. There are $2^d$ children at depth $d$ and each has $s_w\le N/2^d$. Consequently $\sum_e s_w^{p'}\le N^{p'}\sum_{d\ge1}2^{-d(p'-1)}$. Hölder's inequality in the root estimate yields $\|\ell\|_p\gtrsim_p N$.

Finally, each edge crosses exactly $\ell_e$ rank cuts. The sum of cut counts is therefore at least a constant times $N\log N$, by the $p=1$ estimate. Hölder gives an $\ell^p$ cut cost of at least $cN^{1/p}\log N$. For each large $r$, choose the largest complete binary tree with $N\le r$. Then $N\asymp r$, and this tree embeds in $T_3$, giving both profile lower bounds.
