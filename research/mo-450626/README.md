# Almost sure convergence of the exponential-threshold recursion

For the process in Fawen90’s [MathOverflow question 450626](https://mathoverflow.net/questions/450626/almost-sure-convergence-of-a-recursively-defined-sequence), the terminal score converges almost surely to
$$\log\!\left(e^{-s}+(1-e^{-s})e\right).$$

**Proof.** Fix $s\ge0$. In row $n$, write $S_{n,i}$ for the number of acceptances among the first $i$ observations divided by $n$. Thus $S_{n,0}=0$, and $S_{n,n}$ is the score in the question. Given the first $i$ observations, the next independent exponential observation is accepted with conditional probability
$$p_i=1-e^{-s-S_{n,i}}.$$
Put $T_i=e^{s+S_{n,i}}$ and $h=1/n$. On acceptance $T_i$ is multiplied by $e^h$. On rejection it stays fixed. Since $T_i p_i=T_i-1$,
$$\mathbb E[T_{i+1}-1\mid X_1,\ldots,X_i]=e^h(T_i-1).$$
It follows that $M_i=e^{-ih}(T_i-1)$ is a martingale in each row, with $M_0=e^s-1$.

The two possible next values of $M_{i+1}$ differ by $e^{-(i+1)h}T_i(e^h-1)$. Their conditional mean is $M_i$, so the absolute increment is at most this difference. Using $S_{n,i}\le1$ and $e^{1/n}-1\le(e-1)/n$ gives the deterministic bound $C_s/n$, where $C_s=e^{s+1}(e-1)$. For each $\varepsilon>0$, the Azuma–Hoeffding inequality gives
$$\mathbb P\bigl(|M_n-M_0|>\varepsilon\bigr)\le 2\exp\!\left(-\frac{n\varepsilon^2}{2C_s^2}\right).$$
The bound is summable in $n$. Apply the first Borel–Cantelli lemma for $\varepsilon=1,1/2,1/3,\dots$. The terminal martingale value in row $n$ therefore converges almost surely to $e^s-1$. This argument allows all rows to use the same sequence of observations.

Finally $e^{s+S_{n,n}}=1+eM_n$. The limit of the right-hand side is positive, so continuity of the logarithm gives $S_{n,n}\to\log(1+e(e^s-1))-s$, which equals the claimed limit. ∎

Contributed by @Brean0 with Codex.
