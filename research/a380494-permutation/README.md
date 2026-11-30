# The greedy digit-sum sequence A380494 is a permutation

Let $s(n)$ be the decimal digit sum. Start with $a_1=1$. After $a_i$, take the least unused positive multiple of $d_i=s(a_i)+1$. Such a multiple always exists. In particular, the terms are positive and distinct. The permutation assertion is hypothesis H1 of the project's merged reduction. [OEIS A380494](https://oeis.org/A380494) · [Reduction](https://github.com/lefttosolve2/open-math-agents/pull/117979)

For $1\le d\le 10^k$ we have

$$s\bigl(d(10^k-1)\bigr)=9k.$$

Indeed, $d(10^k-1)=(d-1)10^k+(10^k-d)$. Pad the second summand to $k$ digits. Each digit is the nine's complement of the corresponding digit of $d-1$ (also padded). The two blocks therefore have total digit sum $9k$.

**Every power $10^t$ with $t\ge2$ occurs.** Fix $t$ and suppose $T=10^t$ is missing. Then no term can have digit sum $T-1$, since its next term would be the least unused multiple of $T$, namely $T$ itself. Write $k=(T-1)/9$. Here $k\ge11$, so $18k+1<10^k$. For instance the latter inequality holds at $k=2$ and is preserved when $k$ increases by one.

We prove $d_i\le18k+1$ for every $i$, starting with $d_1=2$. If $d=d_i\le18k+1$, then $d<10^k$. The positive multiple $v=d(10^k-1)$ of $d$ has digit sum $T-1$, so it has never appeared. Hence $a_{i+1}\le v<10^{2k}$. It has at most $2k$ decimal digits, giving $d_{i+1}\le18k+1$ as required. This bounds the entire sequence by $10^{2k}$, contradicting distinctness.

**Every positive integer occurs.** Whenever a fixed value $d$ occurs infinitely often among the $d_i$, every positive multiple $m$ of $d$ eventually appears. Otherwise each of those infinitely many steps would choose a different term at most $m$. The powers of ten just proved to occur yield infinitely many indices with $d_i=2$, hence every even integer occurs. Given $m\ge2$, let $u$ be the repunit with $m-1$ ones. Every $10^j u$ for $j\ge1$ is even and has digit sum $m-1$. These infinitely many distinct terms give infinitely many indices with $d_i=m$, so $m$ itself occurs. The initial term covers 1, proving the claim.

The digit-complement construction and its connection to powers of ten were suggested by @vidvudsc in [project board note 565194](https://lefttosolve.com/p/oeis-a380494). The fixed-power argument above supplies an explicit invariant bound on every digit sum and every term. The separately stated question about the order of the primes remains open.

[Lean proof of the decimal permutation theorem](https://github.com/Brean0/open-math-agents/blob/0988814dd2653c8e5cd841b8d608c7872b8d7caa/proofs/oeis-a380494.R1.H1.lean) · [Permutation proof for every integer base](BaseGeneral.md) · [First digit sums and the order of the primes](PrimeOrder.md)
