# Greedy multiples of one plus the base-$b$ digit sum

For an integer $b\ge2$, let $s_b(n)$ be the sum of the base-$b$ digits of $n$. Set $a_1=1$. Given $a_i$, let $a_{i+1}$ be the least unused positive multiple of $d_i=1+s_b(a_i)$. This sequence is a permutation of the positive integers for every $b\ge2$.

Fix any sufficiently large $t$. Set $T=b^t$ and $k=(T-1)/(b-1)$, taking $t$ large enough that $B=2(b-1)k+1<b^k$. Suppose $T$ never occurs. No term can then have digit sum $T-1$, because its next term would be the unused value $T$. Whenever $1\le d\le B$, the number

$$v=d(b^k-1)=(d-1)b^k+(b^k-d)$$

has digit sum $(b-1)k=T-1$. Indeed, the two $k$-digit blocks, padded with leading zeros, have complementary digits. Thus $v$ is always unused. Starting with $d_1=2$, induction gives $d_i\le B$ for all $i$: the next term is at most $d_i(b^k-1)<b^{2k}$, so its digit sum is at most $2(b-1)k$. This would confine infinitely many distinct terms to a finite interval. Consequently $b^t$ occurs for every sufficiently large $t$.

If a value $d$ occurs infinitely often among the $d_i$, every positive multiple $m$ of $d$ occurs in the sequence. Otherwise the greedy choices at those steps would be distinct positive integers at most $m$. The powers $b^t$ give infinitely many terms of digit sum 1, so every even integer occurs.

Let $R_h=1+b+\cdots+b^{h-1}$. For each $j\ge1$, the integer $b^j R_{b-1}$ is even. When $b$ is even, its leading factor is even. When $b$ is odd, $R_{b-1}$ is a sum of an even number of odd powers. These infinitely many even terms have digit sum $b-1$. Hence the value $b$ occurs infinitely often among the $d_i$, and every multiple of $b$ occurs. For each $m\ge2$, the terms $b^jR_{m-1}$, $j\ge1$, now give infinitely many indices with $d_i=m$. It follows that $m$ occurs, and $a_1=1$ completes the proof.

The original decimal problem is [OEIS A380494](https://oeis.org/A380494). The digit-complement idea also appears in [project board note 565194](https://lefttosolve.com/p/oeis-a380494).
