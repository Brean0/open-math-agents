# A projection bound for the bandwidth of square-grid subgraphs

Every subgraph $G$ of the square grid with $n\ge2$ vertices has a linear layout of bandwidth at most

$$
2\sqrt{nH_{n-1}},\qquad H_j=\sum_{d=1}^j\frac1d.
$$

This gives an $O(\sqrt{n\log n})$ upper bound. A $k\times k$ square grid has bandwidth $k$, so the worst case on $n$ vertices is at least $\lfloor\sqrt n\rfloor$ for $n\ge4$ by adjoining isolated vertices. The $O(\sqrt n)$ upper bound asked for by Mingda Qiao remains open here. Jordi Petit i Silvestre posed the same bound in 2001. [Qiao’s question](https://mathoverflow.net/questions/361613) · [Petit, *Layout Problems*, §4.5 and Table 4.1](https://cs.au.dk/~gerth/alcom-ft/TR/ALCOMFT-TR-01-157.pdf#page=137)

## Proof

Write $V\subset\mathbb Z^2$ for the vertex set. For $0\le i<n$, put $s_i=2i/n-1$ and $h_i(x,y)=y-s_ix$. Let $L_i$ be the greatest number of vertices in any strip $a\le h_i\le a+1$, and put $L=\min_i L_i$. For each $i$, choose a strip attaining $L_i$ and a set $E_i$ of exactly $L$ vertices from it.

If $i\ne j$, write $d=|i-j|$. At a common point of the two strips, the difference $h_i-h_j=(s_j-s_i)x$ belongs to a fixed interval of length $2$. Thus the possible integer values of $x$ lie in an interval of length $n/d$. For each such $x$, either strip admits at most two integer values of $y$. Consequently

$$
|E_i\cap E_j|\le 2\left(\frac nd+1\right).
$$

There are $2(n-d)$ ordered pairs of indices at distance $d$. Summing gives

$$
\sum_{i\ne j}|E_i\cap E_j|
\le 4\sum_{d=1}^{n-1}(n-d)\left(\frac nd+1\right)
=4n^2H_{n-1}-2n(n-1).
$$

Let $m(v)$ count the sets $E_i$ containing $v$. By Cauchy–Schwarz,

$$
(nL)^2
=\left(\sum_{v\in V}m(v)\right)^2
\le n\sum_{v\in V}m(v)^2
=n\left(nL+\sum_{i\ne j}|E_i\cap E_j|\right).
$$

It follows that $L(L-1)\le4nH_{n-1}-2(n-1)$. Choose an index $i$ with $L_i=L$ and sort $V$ by $h_i$, breaking ties arbitrarily. Adjacent grid vertices differ in $h_i$ by at most $1$. The endpoints and every vertex ranked between them therefore lie in a common closed strip containing at most $L$ vertices. Their rank difference is at most $L-1$, and $(L-1)^2\le L(L-1)\le 4nH_{n-1}$. This proves the bound. The argument permits disconnected vertex sets and omitted grid edges.

The pairwise strip estimate is a discrete version of the overlap argument for the planar Kakeya maximal function. A related bandwidth-profile question asks which infinite graphs attain the lower bound from their growth rate. [Córdoba (1977)](https://doi.org/10.2307/2374006) · [Huang, Hume, Kelly and Lam, Question 4.4](https://arxiv.org/html/2312.07105v2#S4)

## Reproducible layout

For each slope, sort the integer heights $nh_i(x,y)=ny-(2i-n)x$. A two-pointer scan finds the largest number in a closed interval of length $n$. Returning the order for the best slope takes $O(n^2\log n)$ integer comparisons and $O(n)$ auxiliary space. [Python implementation](verify.py)

Running `python3 verify.py` checks the exact harmonic inequality and every edge span for all 4,095 nonempty subsets of a $4\times3$ grid. It also checks a $12\times12$ grid, a perforated square, two long arms, and components separated by $10^{30}$ lattice units. The layout bandwidths in those four examples are 12, 9, 1, and 1.

## Lean verification

The theorem `GridBandwidth.square_grid_layout` constructs a vertex ordering for an arbitrary finite injective lattice configuration and proves the bound above on every adjacent pair. The file contains the strip count, incidence estimate and harmonic sum. It compiles with Mathlib and uses the axioms `propext`, `Classical.choice` and `Quot.sound`. [Complete Lean proof](SquareGridLayout.lean)
