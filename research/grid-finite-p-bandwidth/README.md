# The finite-$p$ bandwidth profile of the integer grid

Let $k\ge1$ be an integer and $1\le p<\infty$. For a finite graph $G$ with $n$ vertices, define

$$
\operatorname{bw}^p(G)=
\min_{\pi:V(G)\overset{\sim}{\longrightarrow}\{1,\ldots,n\}}
\left(\sum_{uv\in E(G)} |\pi(u)-\pi(v)|^p\right)^{1/p}.
$$

Each unoriented edge occurs once. The profile $\operatorname{bw}^p_{\mathbb Z^k}(r)$ is the maximum over all subgraphs of the nearest-neighbor integer grid having at most $r$ vertices.

**Theorem.** As $r\to\infty$,

$$
\operatorname{bw}^p_{\mathbb Z^k}(r)\asymp_{k,p} r^{1/p+1-1/k}.
$$

This answers Question 4.8 of Huang, Hume, Kelly and Lam for every dimension and every finite exponent in the question. For $k=1$, order the vertices by their integer coordinate. All edge spans are one, and a path of $r$ vertices attains $(r-1)^{1/p}$. Henceforth assume $k\ge2$. [Question 4.8 and the authors’ profile definitions](https://arxiv.org/html/2312.07105v3#S4)

## Upper bound

Let $G$ have $n\ge1$ vertices. Center a half-open unit cube at each vertex and let $f$ be the indicator of their union. The cubes are disjoint, so $\|f\|_a=n^{1/a}$ for every finite $a\ge1$.

For a unit vector $\sigma$, write $Rf(\sigma,t)$ for the integral of $f$ over the hyperplane $\langle x,\sigma\rangle=t$, using hyperplane area measure. Set

$$
q=p+1,\qquad a=\frac{kq}{(k-1)q+1}.
$$

Then $1\le a<k/(k-1)$ and $1/q=k/a-k+1$. The mixed-norm Radon theorem of Oberlin and Stein, applied with angular exponent $1$ and offset exponent $q$, gives

$$
\int_{S^{k-1}}\|Rf(\sigma,\cdot)\|_{L^q(\mathbb R)}\,d\sigma
\le C_{k,p}\|f\|_{L^a(\mathbb R^k)}.
$$

Thus some $\sigma$ satisfies $\|Rf(\sigma,\cdot)\|_q\le C'_{k,p}n^{1/a}$. [Oberlin and Stein, *Mapping Properties of the Radon Transform*, Theorem 1 (1982)](https://iumj.s3-us-west-2.amazonaws.com/abstracts/31046_abs.pdf)

For each integer $j$, let $b_j$ count the vertex centers with projection in $[j,j+1)$. Every point of their cubes has projection in $J_j=[j-\sqrt{k},j+1+\sqrt{k}]$. Orthogonal coordinates and Fubini give

$$
b_j\le\int_{J_j} Rf(\sigma,t)\,dt.
$$

The intervals $J_j$ have bounded length and overlap depending only on $k$. Hölder’s inequality therefore yields

$$
\sum_j b_j^q\le C_{k,p}\|Rf(\sigma,\cdot)\|_q^q
\le C'_{k,p}n^{q/a}.
$$

Order the vertices by projection, breaking ties arbitrarily. Neighboring grid vertices have projections at distance at most one, so their bins coincide or differ by one. Every edge incident to a vertex in bin $j$ consequently has rank span at most $B_j=b_{j-1}+b_j+b_{j+1}$. With maximum degree $2k$,

$$
\sum_{uv\in E(G)} |\pi(u)-\pi(v)|^p
\le 2k\sum_j b_j B_j^p
\le 2k\sum_j B_j^{p+1}
\le 2k\,3^{p+1}\sum_j b_j^{p+1}.
$$

The last inequality follows by convexity and summing the three translates. Finally $q/a=1+p(1-1/k)$. Taking $p$th roots gives the asserted upper bound.

## Lower bound

Take the grid box $\{1,\dots,m\}^k$, with $N=m^k$ and $m\ge2$, and fix any labeling $\pi$. Join each ordered pair $(u,v)$ by the path that changes the coordinates one at a time in numerical order. An edge in coordinate $i$ fixes the target coordinates before $i$ and the source coordinates after $i$. There are at most $m^{k-1}$ choices for the opposite endpoint coordinates in these positions, and at most $m^2$ choices for the two $i$th coordinates. Thus at most $m^{k+1}$ ordered paths use any edge.

Summing the triangle inequality along all these paths gives

$$
\frac{N^3-N}{3}
=\sum_{u,v}|\pi(u)-\pi(v)|
\le m^{k+1}\sum_{xy\in E}|\pi(x)-\pi(y)|.
$$

The total edge span is therefore at least $c N^{2-1/k}$ for an absolute $c>0$. As the box has at most $kN$ edges, Hölder gives

$$
\left(\sum_{xy\in E}|\pi(x)-\pi(y)|^p\right)^{1/p}
\ge (kN)^{1/p-1}\sum_{xy\in E}|\pi(x)-\pi(y)|
\ge c_{k,p}N^{1/p+1-1/k}.
$$

For general large $r$, take $m=\lfloor r^{1/k}\rfloor$ so $N\le r$ and $N\asymp_k r$. This proves the matching lower bound.

The direction selected in the upper bound may depend on $G$ and $p$. The constants also depend on $p$. The argument leaves the ordinary bandwidth endpoint $p=\infty$ open in dimension two.
