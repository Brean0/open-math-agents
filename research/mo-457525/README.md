# Small angles between independent centered random walks

[The original MathOverflow question](https://mathoverflow.net/questions/457525) asks for an explicit function tending to zero that bounds the running minimum angle at infinitely many times.

Suppose the common centered increment law is finitely supported on $\mathbb Z^d$, $d\ge1$, and gives positive mass to a nonzero vector. The walks start at zero. Almost surely, infinitely many simultaneous nonzero endpoints have acute angle smaller than
$$
f(n)=\bigl(\log(n+2)\bigr)^{-1/(2d)}.
$$
This gives the same bound for the running minimum when angles are taken at times with both endpoints nonzero. For the law concentrated at zero there is no such angle to define.

**Positive mass on an annulus.** Let $S_L$ be a sum of $L$ increments and let $v=\mathbb E\|S_1\|^2>0$. Choose a coordinate with variance $\sigma^2>0$. For the sum $Z_L$ of that coordinate, independence and centering give
$$
\mathbb E Z_L^2=L\sigma^2,\qquad
\mathbb E Z_L^4=L\mathbb E Z_1^4+3L(L-1)\sigma^4\le D L^2
$$
with $D=\mathbb E Z_1^4+3\sigma^4$. By Cauchy–Schwarz,
$$
\tfrac12 L\sigma^2 \le
\mathbb E\bigl[Z_L^2\mathbf1_{\{Z_L^2\ge L\sigma^2/2\}}\bigr]
\le (D L^2)^{1/2}\Pr(Z_L^2\ge L\sigma^2/2)^{1/2}.
$$
Thus $\Pr(\|S_L\|\ge a\sqrt L)\ge b$ for $a=\sigma/\sqrt2$ and $b=\sigma^4/(4D)$. Also $\mathbb E\|S_L\|^2=Lv$. Choose $A>a$ so large that $v/A^2\le b/2$. Markov's inequality gives
$$
\Pr(a\sqrt L\le\|S_L\|\le A\sqrt L)\ge b/2
$$
for every $L\ge1$.

**Independent blocks.** Put $t_k=(k!)^8$ and $L_k=t_k-t_{k-1}$ for $k\ge2$. Let $U_k,V_k$ be the two displacements on the block $(t_{k-1},t_k]$. Normalize each by $\sqrt{L_k}$. Partition $[-A,A]^d$ into $\lceil k^{1/d}\rceil^d\le 2^d k$ boxes of equal side and diameter at most $2A\sqrt d\,k^{-1/d}$, with disjoint boundary conventions. Let $p_j$ be the mass of the normalized displacement in box $j$ and in the annulus $a\le\|u\|\le A$. The probability that both normalized displacements occupy the annulus and the same box is
$$
\sum_j p_j^2\ \ge\ \frac{(\sum_j p_j)^2}{2^d k}\ \ge\ \frac{b^2}{2^{d+2}k}.
$$
The block events are independent. The second Borel–Cantelli lemma gives infinitely many successes almost surely.

**Returning to the full walks.** The first Borel–Cantelli lemma and $\mathbb E\|W_t\|^2=vt$ show that almost surely both starting positions of block $k$ have norm at most $k\sqrt{t_{k-1}}$ for all sufficiently large $k$. Indeed, the probability of either failure is at most $2v/k^2$. Since $L_k=(k^8-1)t_{k-1}$, these positions contribute $O(k^{-3})$ after normalization by $\sqrt{L_k}$. On successful blocks the normalized endpoints $u,v'$ therefore satisfy $\min(\|u\|,\|v'\|)\ge a/2$ and $\|u-v'\|=O(k^{-1/d})$. The distance between their unit directions is at most $2\|u-v'\|/\min(\|u\|,\|v'\|)$. Their ordinary angle is at most $\pi/2$ times this chord length, and their acute angle is no larger.

Finally $\log(t_k+2)=O(k\log k)$. Hence $k^{-1/d}(\log(t_k+2))^{1/(2d)}\to0$. Every sufficiently late successful block gives an angle strictly less than $f(t_k)$.
