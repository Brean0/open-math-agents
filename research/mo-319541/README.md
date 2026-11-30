# An outward-moving isolated zero in consecutive random derivatives

Linas asks whether the apparently inward motion of the zeros of a differentiated exponential generating function persists almost surely. Take the integer sampling rule suggested in the question, with independent coefficients $a_n$ uniform on $\{2,\ldots,n\}$ for $n\ge2$. The first two coefficients can be arbitrary. Write $E(z)=\sum_{n\ge0}a_nz^n/n!$. Almost surely there are infinitely many $k$ with the following properties. [Original question](https://mathoverflow.net/questions/319541/flow-of-zeros-in-the-shifted-exponential-generating-function)

* Each of $E^{(k)}$ and $E^{(k+1)}$ has exactly one zero, counting multiplicity, in $|z|<9/4$. These zeros are real. The former has modulus less than $5/4$, and the latter has modulus greater than $3/2$.
* The straight-line interpolation $(1-t)E^{(k)}+tE^{(k+1)}$, $0\le t\le1$, has exactly one zero in that same disk for every $t$. It is a simple real zero whose modulus increases strictly and smoothly throughout the step.

The first assertion concerns the nearest zeros in the two actual frames and needs no choice of interpolation. The second gives an explicit tracking rule. Questions about a canonical global flow or a typical direction of motion remain open.

## A deterministic block of 25 coefficients

Set $F=E^{(k)}/k$ for $k\ge2$ and let
$$P(z)=(z+1)(z+3)(z+6)/64.$$
Its exponential Taylor coefficients $c_j=P^{(j)}(0)$ are $(18,27,20,6)/64$ followed by zeroes. Suppose
$$|a_{k+j}/k-c_j|<2^{-20}\qquad(0\le j\le24).$$
Then on $|z|\le5/2$, each of $F,F',F'',F'''$ differs from its polynomial counterpart by less than $1/4096$. Indeed for derivative order $s\le3$ the specified coefficients contribute at most $e^{5/2}2^{-20}<13\cdot2^{-20}$. From $j=25-s$ onwards the terms are bounded by $(1+j+s)(5/2)^j/j!$ since $a_{k+j+s}/k\le1+j+s$. Successive ratios decrease. Summing a geometric majorant from its first ratio gives the claimed bound; the accompanying script checks the four rational inequalities.

## Isolating the moving zero

Write $P_t=(1-t)P+tP'$. For $0<t<1$ the signs of $P_t$ at $-6,-3,-2,-1$ are respectively $+,-,-,+$. The leading coefficient is positive, so the cubic has one real root below $-6$, one between $-6$ and $-3$, and one between $-2$ and $-1$. At $t=0$ the displayed factorization gives the roots, and at $t=1$ the two roots of $P'$ are $(-10\pm\sqrt{19})/3$.

For a polynomial whose roots are all negative and real, its minimum modulus on a circle centered at zero occurs at the negative real point of the circle: this holds separately for each linear factor. At radius $9/4$, both $P(-9/4)$ and $P'(-9/4)$ are at most $-45/1024$. Therefore every $P_t$ has modulus at least $45/1024$ on the boundary. Rouché's theorem now gives exactly one zero of $F_t=(1-t)F+tF'$ inside that circle for every $t$. Conjugation leaves its zero set invariant, so the one zero is real and simple. The same comparison for $P$ at radius $5/4$ and for $P'$ at radius $3/2$ gives one zero of $F$ inside the smaller circle and zero zeros of $F'$ inside the larger one. Positivity of the Taylor coefficients at nonnegative real arguments places the isolated zeros on the negative axis.

Let $r_0,r_1$ be the zeros of $F,F'$ in the common disk. The modulus inequalities give $r_1<r_0<0$. Throughout $[-5/2,0]$ we have $F''>0$ and $F'''>0$, since $P''\ge5/64$ and $P'''=6/64$. Thus $F'\ge0$ and $F\le0$ on $[r_1,r_0]$, strictly in the interior. Each $F_t$ has its root $r_t$ between $r_1$ and $r_0$. Its slope there is positive: in the interior this follows from $(1-t)F'+tF''>0$, and the endpoint slopes are $F'(r_0)>0$ and $F''(r_1)>0$. The implicit-function theorem gives
$$r_t'=-\frac{F'(r_t)-F(r_t)}{(1-t)F'(r_t)+tF''(r_t)}<0.$$
Multiplication by $k$ restores the original derivative frames without changing their zeros.

## Why the block occurs infinitely often

For every sufficiently large $k$ and every $0\le j\le24$, the interval $|a_{k+j}/k-c_j|<2^{-20}$ contains at least $2^{-22}k$ admissible integers. This includes $c_j=0$, where the interval has a one-sided intersection with $\{2,\ldots,k+j\}$. Since there are at most $2k$ choices for each coordinate when $k\ge24$, independence gives a common positive lower bound $(2^{-23})^{25}$ for the block probability. Along disjoint blocks starting at $k=25m$ the events are independent. The second Borel–Cantelli lemma gives infinitely many occurrences almost surely.

Miika Nikula's frequent-hypercyclicity theorem treats derivatives with identically distributed coefficients having full complex support. The integer model here has varying bounded real supports. The finite-block argument above proves the particular recurrence needed directly. [Nikula, *Frequent hypercyclicity of random entire functions for the differentiation operator*](https://arxiv.org/abs/1209.6209)
