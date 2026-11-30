# Quantitative bounds on a possible prime inversion

Let $S$ denote decimal digit sum, and $a_n$ the terms of A380494 at positive indices. Set $\tau(s)=\min\{n:S(a_n)=s\}$. The decimal permutation theorem ensures existence.

## A short multiple of prescribed digit sum

If $b$ is coprime to 9 and $s\ge 18(1+\lceil\log_{10}(9b)\rceil)$, then there exists a positive multiple $x$ of $b$ with

$$ S(x)=s, \qquad x<9b\,10^{\lfloor s/9\rfloor}. $$

Put $L=\lceil\log_{10}(9b)\rceil$. On $\{1,\ldots,9\}$ consider the permutation sending $v$ to the representative $u$ for which $b(u-v)\equiv s\pmod 9$. Summing the differences $S(bu-1)-S(bv-1)$ over these nine ordered pairs gives zero. Choose a pair with nonnegative difference $\Delta$. Then $0\le\Delta\le 9L$ and $\Delta\equiv s\pmod9$. For $k=(s-\Delta)/9$ we have $L\le k\le\lfloor s/9\rfloor$. The positive integer

$$x=bu\,10^k-bv=(bu-1)10^k+(10^k-bv)$$

has disjoint digit blocks. The low block is the nines-complement of $bv-1$ padded to length $k$. Hence $S(x)=9k+\Delta=s$, and the size bound follows.

## Crossings of powers of ten

Let $T=10^K$ and $C=9K+1$, and take the first term $W\ge T$. Its driver $d$ is at most $C$, every smaller positive multiple of $d$ has already appeared, and $T\le W<T+C$. Suppose $K$ is sufficiently large. There is a $b\le C$ coprime to $9$ such that at least $cT/(C\sqrt K)$ initial positive multiples of $b$ have appeared by $W$, for an absolute constant $c>0$.

For $3\nmid d$ take $b=d$, which has at least $\lfloor(T-1)/d\rfloor$ initial multiples. Otherwise put $H=\lceil\log_{10}(2C)\rceil$ and $M=10^H$. Partition $[0,T)$ into intervals of $M$ consecutive integers. Each interval contains at least $\lfloor M/d\rfloor\ge M/(2d)$ multiples of $d$, including zero if it lies in the interval. Over the $10^{K-H}$ block indices, counted with their leading zeros, the mean digit sum is $4.5(K-H)$ and its variance is $8.25(K-H)$. By Chebyshev, at least half these indices have digit sum within $5\sqrt K$ of that mean. Because the low block of $H$ digits has digit sum in $[0,9H]$, at least $T/(4d)-1$ positive multiples of $d$ below $T$ have digit sums belonging to a single interval of length at most $10\sqrt K+9H+1$. They all occurred before $W$. Some common digit sum $t$ therefore occurs at least $cT/(d\sqrt K)$ times, since $H=O(\log K)$. We have $3\mid t$ and $b=t+1\le C$. The indicated terms have distinct successors divisible by $b$, including $W$ when applicable. At the largest of $R$ such successors, every smaller positive $b$-multiple was already used, so at least $R$ initial positive multiples of $b$ have appeared by $W$.

Choose

$$K=\left\lceil s/9+\tfrac32\log_{10}s+A\right\rceil$$

for a sufficiently large absolute constant $A$. For all sufficiently large $s$ this implies $cT/(C\sqrt K)>9\,10^{\lfloor s/9\rfloor}$. The preceding construction produces a multiple of $b$ with digit sum $s$ whose quotient by $b$ lies in the guaranteed initial segment. Consequently it appears by the first crossing of $T$. Every term through this crossing has digit sum at most $9K$, because all earlier values are below $10^K$ and $W$ exceeds $10^K$ by less than $9K+1$.

If a prime $q>p$ appears before $p$, its preceding value has digit sum $q-1$ and occurs before $\tau(p-1)$. Taking $s=p-1$ proves

$$q-p\le \tfrac{27}{2}\log_{10}p+O(1).$$

This improves the coefficient $36$ of the previous logarithmic bound. It leaves small prime gaps unresolved.

## A limitation on direct comparison

For the twin primes $107,109$, the value $x=10^{12}-1$ has digit sum $108$ and is divisible by $37$ because $10^3\equiv1\pmod{37}$. No positive multiple of $37$ below $x$ has digit sum $106$. Indeed, with twelve-digit leading-zero padding, every integer $y<x$ of sum $106$ satisfies $x-y=10^i+10^j$ for some $0\le i,j<12$. Each power of $10$ modulo $37$ belongs to $\{1,10,26\}$, and no pair of these residues sums to zero. The same obstruction holds at every length divisible by three. Thus the greedy fact that all earlier multiples of a single driver have appeared cannot universally guarantee the previous prime's digit sum, even at concrete prime parameters. This comparison gives no chronological claim about $x$ in the sequence.

For a concrete constant, take $s\ge1000$ and $K=\lceil s/9+1.5\log_{10}s+4\rceil$. Then $K\ge100$, $C\le2s$, $K\le s$, and $H\le\sqrt K$. These follow at the lower endpoints and from the derivatives of the displayed elementary functions. In particular the good digit sums occur among fewer than $20\sqrt K$ integer values. As $T\ge20d$, we have $T/(4d)-1\ge T/(5d)$. Thus we may take $c=1/100$ in the crossing estimate. Furthermore $T\ge10^{s/9}10^4s^{3/2}$ guarantees $T/(100 C\sqrt K)>9\,10^{\lfloor s/9\rfloor}$. The digit length hypothesis for the short multiple follows from $s\ge1000$ and $9b\le18s$. This gives $q-p\le13.5\log_{10}(p-1)+45$ whenever $p-1\ge1000$.

## A necessary condition on the used multiples

For any prefix ending in a term $z$, let $L_d$ be the largest term selected by driver $d$, with zero for an unused driver. Its entire set of used values is exactly

$$\{1\}\cup\bigcup_{d\ge2}\{d j:1\le j,\ d j\le L_d\}.$$

Indeed at the time $L_d$ was chosen all its smaller positive $d$-multiples were already present; conversely each term after 1 was chosen by one of the indicated drivers. Writing $v_d(t)$ for the smallest positive $d$-multiple of digit sum $t$, taking infinity when none exists, an inversion $q>p$ gives $L_b<v_b(p-1)$ for every $b$ in the prefix ending at $q$, provided $S(q)\ne p-1$. The predecessor of $q$ forces $L_d\ge v_d(q-1)$ for at least one driver $d$.

Given lower bounds on the $L_d$, form the implied union $U$ above. For each $t$, the count $R=\#\{u\in U:S(u)=t\}$ forces $L_{t+1}\ge(t+1)(R-[S(z)=t])$, because the distinct successors of these terms, with a possible exception for $z$, were selected by that driver. Repeatedly applying these inequalities is sound even when it enlarges previously used lower bounds. The starting driver range can be cut off by the decimal-crossing bound. This provides a finite sufficient test for excluding a particular pair without generating the whole trajectory.

## Exact prime positions on arbitrarily long runs

Let $p_n$ be the $n$th prime and $r_n$ the $n$th prime term of A380494. The permutation theorem makes $(r_n)$ a rearrangement of the primes. In fact,

$$r_n=p_n+O(\log p_n).$$

If $r_n>p_n$, one of the first $n$ primes is absent from the first $n$ prime terms. Call it $p$. Since $r_n$ precedes $p\le p_n$, the inversion bound controls $r_n-p_n$. If $r_n<p_n$, one of the earlier prime terms must be at least $p_n$. Applying the inversion bound to it and $r_n$ again gives the estimate. The finitely many small primes cause only finitely many inversions because each appears at a finite index.

Moreover, $(r_n)$ agrees with $(p_n)$ at the exact indices of arbitrarily long consecutive runs, arbitrarily far from the start. For all sufficiently large $k$, a gap $p_{k+1}-p_k>C\log p_k$, with $C$ a sufficiently large absolute constant, separates the two sets $\{p_1,\ldots,p_k\}$ and $\{p_{k+1},p_{k+2},\ldots\}$ in the sequence of prime terms. Otherwise some $q\ge p_{k+1}$ would precede a $p\le p_k$ with $q-p>C\log p_k$, contradicting the inversion bound. For any fixed $h$, Ford, Maynard and Tao proved the existence of arbitrarily late chains of $h$ consecutive prime gaps whose minimum divided by $\log p_k$ tends to infinity. The logs at the other $h$ indices are asymptotic to $\log p_k$, for example by Bertrand's postulate. All $h$ gaps therefore separate the prime terms in the stated sense. Each of the $h-1$ internal primes occurs at its precise natural ordinal position.

Reference: Kevin Ford, James Maynard and Terence Tao, “Chains of large gaps between primes,” in *Irregularities in the Distribution of Prime Numbers*, Springer, 2018, pp. 1–21. [Authors’ preprint](https://arxiv.org/abs/1511.04468). These deductions concern the prime-order conjecture H2 and leave open the possibility of inversions in short gaps.
