# The exponential rate for the running minimum of exponential random walks

Let $X_1,X_2,\ldots$ be independent exponential random variables of mean one, and write $S_k=X_1+\cdots+X_k$. Then
$$
\lim_{n\to\infty}\frac1n\log
 \Pr\!\left(\min_{1\le k\le n}\frac{S_k-k}{\sqrt k}\ge\sqrt n\right)
 =-\frac12-\log 2+\frac34\log 3.
$$
This gives the leading constant requested in [MathOverflow question 468731](https://mathoverflow.net/questions/468731/running-minimum-of-exponential-random-walks).

## An upper bound from the concave barrier

For fixed $n$, set $g_0=0$, $g_k=k+\sqrt{nk}$, and $d_i=g_i-g_{i-1}$. The event $A_n$ in the theorem is exactly $S_k\ge g_k$ for all $1\le k\le n$. The increments
$$
d_i=1+\frac{\sqrt n}{\sqrt i+\sqrt{i-1}}
$$
decrease with $i$. Therefore $\lambda_i=1-1/d_i$ decrease and lie in $(0,1)$. On $A_n$, summation by parts gives
$$
\sum_{i=1}^{n}\lambda_i(X_i-d_i)
 =\lambda_n(S_n-g_n)+\sum_{j=1}^{n-1}(\lambda_j-\lambda_{j+1})(S_j-g_j)\ge0 .
$$
By Markov's inequality applied to the exponential, independence, and the exponential moment formula,
$$
\Pr(A_n)\le\prod_{i=1}^n \frac{\exp(-\lambda_i d_i)}{1-\lambda_i}
 =\exp\!\left(-\sum_{i=1}^n I(d_i)\right),
 \qquad I(u)=u-1-\log u .
$$

For each $a\in(0,1)$, on $a\le i/n\le1$ the numbers $d_i$ approach $1+1/(2\sqrt{i/n})$ uniformly as $n\to\infty$. At the remaining indices $0\le I(d_i)\le d_i-1$, so for $j=\lfloor an\rfloor$ their sum is at most $\sqrt{nj}\le n\sqrt a$. The limiting integrand has the corresponding bound $1/(2\sqrt t)$. Consequently
$$
\lim_{n\to\infty}\frac1n\sum_{i=1}^n I(d_i)
 =C=\int_0^1 I\!\left(1+\frac{1}{2\sqrt t}\right)\,dt .
$$
This proves the upper bound $-C$.

## A matching lower bound

Fix $\eta>0$ and set $m=\lfloor n^{2/3}\rfloor$. For $i\le m$, require $(1+\eta)d_i\le X_i\le(1+2\eta)d_i$, an event $B_n$. It ensures $S_k\ge(1+\eta)g_k$ through time $m$. Since $d_i\ge1$,
$$
\Pr(B_n)=e^{-(1+\eta)g_m}\prod_{i=1}^m(1-e^{-\eta d_i})
 \ge e^{-(1+\eta)g_m}(1-e^{-\eta})^m
 =e^{-o(n)} ,
$$
where $g_m=m+\sqrt{nm}=o(n)$.

On the independent remaining coordinates $i>m$, use the product law $Q$ under which $X_i$ is exponential of mean $\mu_i=(1+\eta)d_i$. Put $Y_i=X_i-\mu_i$ and $\theta_i=1-1/\mu_i$. The original product density on these coordinates relative to $Q$ is
$$
\frac{dP}{dQ}
 =\exp\!\left(-\sum_{i=m+1}^n I(\mu_i)-\sum_{i=m+1}^n\theta_iY_i\right).
$$
Under $Q$, the $Y_i$ are independent, centered and have variances $\mu_i^2$. From $d_i\le1+\sqrt{n/i}$,
$$
\sum_{i=m+1}^n \mu_i^2=O_\eta(n\log n).
$$
Kolmogorov's maximal inequality now shows that
$$
Q\!\left(\max_{m<k\le n}\left|\sum_{i=m+1}^kY_i\right|>\eta g_m/2\right)
 = O_\eta\!\left(\frac{n\log n}{g_m^2}\right)=o(1),
$$
since $g_m^2\ge nm$. Also $0\le\theta_i\le1$, so Chebyshev's inequality gives
$$
Q\!\left(\left|\sum_{i=m+1}^n\theta_iY_i\right|>n^{3/4}\right)
 =O_\eta(n^{-1/2}\log n)=o(1).
$$
Let $D_n$ be the event where both displayed deviations stay within their bounds. On $B_n\cap D_n$, for each $k>m$,
$$
S_k\ge (1+\eta)g_k-\eta g_m/2\ge g_k .
$$
By independence of the first $m$ coordinates and the density identity on the rest,
$$
\Pr(A_n)\ge \Pr(B_n)\,Q(D_n)
 \exp\!\left(-\sum_{i=m+1}^n I(\mu_i)-n^{3/4}\right).
$$
Extend the notation $\mu_i=(1+\eta)d_i$ to all indices. The rate function is nonnegative, and $g_n=2n$, so
$$
\sum_{i=m+1}^n I(\mu_i)
 \le\sum_{i=1}^n I((1+\eta)d_i)
 =\sum_{i=1}^n I(d_i)+2n\eta-n\log(1+\eta).
$$
Taking the lower limit gives at least $-C-2\eta+\log(1+\eta)$. Sending $\eta$ down to zero proves the matching bound.

Finally, substituting $u=\sqrt t$ and integrating by parts gives
$$
\int_0^1\log\!\left(1+\frac{1}{2\sqrt t}\right)\,dt
 = \log(3/2)+\int_0^1\frac{u}{2u+1}\,du
 =\frac12+\frac34\log3-\log2.
$$
Since $\int_0^1(2\sqrt t)^{-1}\,dt=1$, it follows that $C=\tfrac12+\log2-\tfrac34\log3>0$. Positivity also follows directly from $I(u)>0$ for $u>1$.
