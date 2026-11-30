# Unboundedly many distinct sine values in one dyadic interval

For every positive integer $M$, some open dyadic interval $(2^{-k-1},2^{-k})$ contains at least $M$ distinct members of the sequence
$$x_n=2^{-n}\sin^2 n,\qquad n=1,2,\ldots.$$
Consequently no constant bounds the number of distinct values in the closed intervals in Anthony’s [MathOverflow question 420694](https://mathoverflow.net/questions/420694/distribution-of-frac-sinn22n-in-dyadic-intervals).

**Proof.** Choose $M$ pairwise disjoint open intervals $(a_i,b_i)$ inside $(1/2,1)$. Work on the circle $\mathbb R/\pi\mathbb Z$, on which $\sin^2$ is well defined. We construct nonnegative integer offsets $j_1,\ldots,j_M$ and a nonempty open arc $U$ on which
$$a_i<2^{j_i}\sin^2(x-j_i)<b_i\qquad(1\le i\le M).$$

Begin with any open arc. Suppose the first $m$ inequalities hold on an arc $U$. Choose a smaller open arc $V$ whose closure lies inside $U$, and let $c=(a_{m+1}+b_{m+1})/2$. Every tail of the integers modulo $\pi$ is dense because $1/\pi$ is irrational. We can therefore choose an integer $j$ larger than the previous offsets with residue in $V$, large enough that
$$\delta_j=\arcsin\sqrt{c/2^j}$$
is smaller than the distance from the closure of $V$ to the complement of $U$. At the point $x=j+\delta_j$ on the circle we have $2^j\sin^2(x-j)=c$. By continuity this value stays in $(a_{m+1},b_{m+1})$ on a nonempty open arc inside $U$. Taking $j_{m+1}=j$ completes the induction.

Apply density once more to choose an integer $k>\max_i j_i$ whose residue is in the final arc. For $n_i=k-j_i>0$,
$$2^k x_{n_i}=2^{j_i}\sin^2(k-j_i)\in(a_i,b_i).$$
These intervals are disjoint, so the $M$ values are distinct. Each belongs to $(2^{-k-1},2^{-k})$ after division by $2^k$. ∎

Brian Nguyen (@Brean0), with Codex, November 30, 2026.
