# A stationary random distribution with no finite-jet characteristic exponent

[Goulifet’s question on MathOverflow](https://mathoverflow.net/questions/159641) asks whether every stationary generalized process with independent values on disjoint supports has a characteristic functional of the form
$$
L(\varphi)=\exp\!\left(\int_{\mathbb R} f(\varphi(t),\ldots,\varphi^{(N)}(t))\,dt\right)
$$
for some finite integer $N$ and continuous $f:\mathbb R^{N+1}\to\mathbb C$ with $f(0)=0$. On the usual space $\mathcal D=C_c^\infty(\mathbb R;\mathbb R)$ the answer is **no**. The counterexample below addresses the finite-order assertion. The source also asks which integrands give a positive-definite functional.

## The random distribution

Let the points $t$ of a homogeneous Poisson process of intensity one carry independent marks $K_t$, independent of the points, with $\mathbb P(K_t=k)=p_k=2^{-k-1}$ for integers $k\ge0$. Put
$$
X(\varphi)=\sum_t \varphi^{(K_t)}(t).
$$
Almost surely every bounded interval contains finitely many points. On this single event, for every compact $C$, evaluation on tests supported in $C$ is a finite sum of derivative evaluations. It is bounded by the number of points in $C$ times the maximum of the sup norms of the derivatives up to the largest mark in $C$ (and is zero if there are no points). This defines one distribution on $\mathcal D$ for each such realization. Each evaluation is a measurable random variable. Translation invariance of the marked process gives stationarity. Evaluations on tests with disjoint supports use independent Poisson restrictions.

For a test supported in a bounded interval $I$, condition on the number of points in $I$. Given that number, the locations are independent and uniform on $I$. Averaging over their marks and then over the Poisson count gives
$$
L(\varphi)=\mathbb E\exp(iX(\varphi))=
\exp\!\left(\int_{\mathbb R}\sum_{k=0}^\infty p_k
             (e^{i\varphi^{(k)}(t)}-1)\,dt\right).
$$
The sum in the integral is absolutely bounded by $2$ and vanishes outside the support of the test.

For completeness, $L$ is continuous in the test-function topology. Given $\varepsilon>0$, write $I_j=[j,j+1)$ for $j\in\mathbb Z$. Choose cutoffs $b_j$ so that $2\sum_j\mathbb P(K>b_j)<\varepsilon$, for example by assigning each interval a summable positive error. For any tests $\varphi,\psi$, the absolute difference of their displayed exponents is at most
$$
\varepsilon+q(\varphi-\psi),\qquad
q(h)=\sum_{j\in\mathbb Z}\max_{0\le k\le b_j}\sup_{x\in I_j}|h^{(k)}(x)|.
$$
This follows by splitting the mark sum and using $|e^{ia}-e^{ib}|\le |a-b|$ on its finite part. The seminorm $q$ restricts to a continuous seminorm on each fixed-compact test space, since only finitely many intervals contribute. Thus $q$ is continuous for the locally convex inductive limit topology on $\mathcal D$.

## Ruling out every finite order

Suppose the proposed representation holds at order $N$ and set $k=N+1$. Choose a real smooth compactly supported cutoff $\chi$ equal to one on a neighborhood of $[0,2\pi]$. For positive integers $m$ take
$$
\varphi_m(t)=m^{-k}\chi(t)\cos(mt).
$$
The supports lie in one compact interval. For $0\le r\le N$, the product rule gives $\|\varphi_m^{(r)}\|_\infty=O(m^{r-k})\to0$. Continuity of $f$ at zero and $f(0)=0$ force the integral of $f$ on these tests to tend to zero, hence $L(\varphi_m)\to1$.

On $[0,2\pi]$, however, $\varphi_m^{(k)}(t)=\cos(mt+k\pi/2)$. Every term in the real part of the Poisson exponent is nonpositive. Keeping only the term with mark $k$ on this interval gives
$$
|L(\varphi_m)|\le \exp(-p_k c),\qquad
c=\int_0^{2\pi}(1-\cos(\cos u))\,du>0.
$$
The integral equals the same constant for each positive integer $m$ by periodicity and a change of variable. Positivity follows from continuity and the strictly positive integrand at $u=0$. The uniform upper bound is strictly below one, a contradiction for every proposed $N$.

## Relation to earlier results

Hida and Ikeda specify the compactly supported smooth test space when identifying disjoint-support independence with the Gel’fand–Vilenkin definition (Definition 2.6). [Paper](https://digicoll.lib.berkeley.edu/record/113047/files/math_s5_v2_p1_article-08.pdf)

M. M. Rao’s representation theorem uses a finite-order hypothesis, defined in terms of continuity for a fixed number of derivatives. The oscillating tests above exhibit exactly where that additional hypothesis fails. [Rao, Theorem 2.7](https://doi.org/10.1137/1116050)

J. N. Pandey studies a proposed positivity criterion for a prescribed finite-order integrand. His example exploits a term whose integral vanishes and concerns the separate question about integrands. [Pandey, 1979](https://doi.org/10.4153/CMB-1979-027-4)
