# How often can a birth follow a death within ε?

Brian Nguyen (Brean0), 30 November 2026. The model and proposed bounds are due to [unwissen, MathOverflow 509579](https://mathoverflow.net/questions/509579/concentration-inequalities-for-a-specific-type-of-random-variables).

Let births form a unit-rate Poisson process from time zero. Each birth independently receives a unit-exponential lifetime. Write $M_{n,\epsilon}$ for the number of births in $[0,n]$ with a death in the preceding window of length $\epsilon$. Put $L=\log(1/\epsilon)$. Then

$$
\lim_{\epsilon\downarrow0}\liminf_{n\to\infty}
  \frac1n\log\Pr(M_{n,\epsilon}>n/L)
=
\lim_{\epsilon\downarrow0}\limsup_{n\to\infty}
  \frac1n\log\Pr(M_{n,\epsilon}>n/L)=-1.
$$

Thus the proposed exponent of $-\infty$ at this shrinking threshold is false. At every fixed $\delta>0$, the exponent for $M_{n,\epsilon}>\delta n$ does tend to $-\infty$, as the author needed. The bounds below give both answers.

## An independent event in each unit interval

In a block $[j,j+1)$ require exactly one birth in its first quarter. Require that birth's lifetime to belong to $[1/2,5/8]$. Its death time $d$ then lies between $j+1/2$ and $j+7/8$. Finally require a birth in $(d,d+\epsilon)$, where $0<\epsilon\le1/8$. Conditional on the first-quarter data and its mark, the last interval lies wholly in the unexplored part of the block. The probability of all three requirements is

$$
u_\epsilon=\tfrac14 e^{-1/4}(e^{-1/2}-e^{-5/8})(1-e^{-\epsilon}).
$$

Every successful block supplies a different qualifying birth. Success depends only on the births and their marks in that block, so the block events are independent even though a birth in another block could also qualify. For $L>1$ and all sufficiently large $n$, take $k=\lfloor n/L\rfloor+1\le n$. Requiring success in the first $k$ blocks gives $\Pr(M_{n,\epsilon}>n/L)\ge u_\epsilon^k$. Consequently the inner lower limit is at least $\log(u_\epsilon)/L$, which tends to $-1$.

## A counting-process upper bound

Reveal each lifetime at its birth. Let $B_t$ be the total number of births, and let $H_t$ be one if $t$ lies in $(d,d+\epsilon]$ for some death time $d$, and zero otherwise. This left-continuous adapted version is predictable. The original windows differ only at endpoints. Almost surely no birth coincides with a death or its translate by $\epsilon$, since the birth times and independent lifetimes have continuous laws. Thus $M_{n,\epsilon}=\int_0^n H_t\,dB_t$ almost surely. Its compensator is $A_n=\int_0^n H_t\,dt$. Each death contributes at most $\epsilon$ to this length, and every death before $n$ belongs to a birth before $n$. Hence $A_n\le\epsilon B_n$.

For $\theta>0$ the Poisson exponential supermartingale gives
$\mathbb E\exp\{\theta M_{n,\epsilon}-(e^\theta-1)A_n\}\le1$.
This follows first for simple predictable integrands from the conditional Poisson generating function and then for bounded predictable integrands by approximation. For $C>1$ split according to $B_n\le Cn$. Since $B_n$ is Poisson with mean $n$, for $a>C\epsilon$ optimizing at $\theta=\log(a/(C\epsilon))$ gives

$$
\Pr(M_{n,\epsilon}>a n)\le
\exp\{-n[a\log(a/(C\epsilon))-a+C\epsilon]\}
+\exp\{-n[C\log C-C+1]\}.
$$

With $a=1/L$ the first exponent in brackets tends to $1$. Take $C=4$, for which $C\log C-C+1>1$. This gives an outer upper limit of at most $-1$ and completes the equality. For fixed $a=\delta>0$ the first bracket tends to infinity at each fixed $C$. The second bracket can be made arbitrarily large by choosing $C$, proving the fixed-threshold assertion as well.
