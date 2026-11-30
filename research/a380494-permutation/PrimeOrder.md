# First digit sums and the positions of primes in A380494

Write $S(x)$ for the decimal digit sum and let $\tau(s)$ be the first index with $S(a_n)=s$. Every positive term is used at most once. For every integer $s\ge100$, put $h=\lfloor\log_{10}s\rfloor+1$ and $K=\lceil s/9\rceil+4h+8$. Then

$$
\frac{10^{s/9-1}}{s+1}\ \le\ \tau(s)\ \le\ 10^K+9K+1.
$$

In particular $\log_{10}\tau(s)=s/9+O(\log s)$. If a larger prime $q$ appears before a prime $p\ge101$, then $q-p\le 36h+80$ with $h$ the number of decimal digits in $p-1$. Thus any failure of natural prime order must involve primes separated by at most a logarithmic gap. The conjecture that there are no inversions remains open. [OEIS A380494](https://oeis.org/A380494)

## Crossing a decimal threshold

Whenever the driver is $d=S(a_n)+1$, the next term is the least unused positive multiple of $d$. When that term is $W$, every positive multiple of $d$ below $W$ is already in the history. If the largest previous term is $U$, the first multiple of $d$ greater than $U$ is at most $U+d$, so $W\le U+d$.

Take $T=10^K$ and $C=9K+1$. There is a first term $W\ge T$, since an infinite sequence of distinct positive integers is unbounded. Every preceding term is less than $T$. The driver $d$ giving $W$ is at most $C$, so $T\le W<T+C$. All $\lfloor(T-1)/d\rfloor$ positive multiples of $d$ below $T$ are present before $W$. Their number is at least $T/(2C)$, since $T\ge2C+2$.

**Claim.** By the index of $W$, there is an integer $1\le b\le C$ coprime to $9$ such that all multiples $b j$ for positive integers $j\le T/(2C^2)$ have appeared.

If $3\nmid d$, take $b=d$. Otherwise every previously mentioned multiple of $d$ has digit sum divisible by $3$. These sums lie between $1$ and $9K$, so some sum $t$ occurs on at least $T/(2C^2)$ of these terms. The terms immediately following those occurrences are distinct multiples of $b=t+1$, and $\gcd(b,9)=1$. Among $r$ such outputs the largest is at least $r b$. At its selection every smaller multiple of $b$ has already appeared, proving the claim. The last of these outputs may be $W$ itself.

## Constructing the desired digit sum

Set $B=h+2$. For $s\ge100$ one has $C\le s+36h+81<10^{h+1}$ and $18B\le s$. For the latter inequality, $s\ge100$ handles $h=3$ and $10^{h-1}\ge18(h+2)$ for $h\ge4$. As $b$ is coprime to $9$, there is a multiple $A$ of $b$ among $b,2b,\ldots,9b$ with $A\equiv s\pmod 9$. Thus $S(A)\equiv s\pmod9$, $A<10^B$, and $k=(s-S(A))/9\ge B$.

For $1\le b\le10^k$, the digits in
$$
b(10^k-1)=(b-1)10^k+(10^k-b)
$$
have sum $9k$. The low $k$ digits are the digitwise nines-complement of $b-1$ padded to $k$ digits. The two blocks in
$$
x=A10^{k+B}+b(10^k-1)
$$
are disjoint because $b<10^B$. Hence $b\mid x$ and $S(x)=S(A)+9k=s$. Moreover,
$$
x<10^{k+2B}\le10^{\lceil s/9\rceil+2h+4}<T/(2C^2).
$$
The last inequality follows from $C<10^{h+1}$. The claim shows that $x$ has appeared by $W$. By that time the sequence has used only distinct positive integers at most $W$, so $\tau(s)\le W<T+C$.

For the lower bound let $M$ be the maximum through time $\tau(s)$. A number of digit sum $s$ has at least $s/9$ decimal digits, giving $M\ge 10^{s/9-1}$. The term $M$ was selected with driver at most $9\log_{10}M+10$. Its multiples up to $M$ had all appeared by then, so $\tau(s)\ge M/(9\log_{10}M+10)$. The function $u/(9\log_{10}u+10)$ is increasing for $u\ge1$. Substitution gives the asserted lower bound.

## Prime inversions

A prime $p$ appears immediately after the first term of digit sum $p-1$. Indeed all drivers are at least $2$, so no earlier driver other than $p$ could have selected $p$. At the first occurrence of driver $p$, its least unused positive multiple is $p$ itself.

Let $s=p-1$. Every term up to $W$ has digit sum at most $9K$. This holds for terms below $10^K$; for $W=10^K+v$ with $0\le v<C<10^{h+1}$ it follows from $S(W)=1+S(v)\le1+9(h+1)\le9K$. If the prime $q$ appeared before $p$, its predecessor came before $\tau(s)$, hence no later than $W$. Consequently $q-1\le 9K$, giving $q-p\le9K-s\le36h+80$.

## Exact computation

The single-process checker in `order.cpp` keeps a cursor for each driver and a bit for each used positive number. Its first 50,000,000 terms contain all primes through $73$ in increasing order. The digit sums $58,60,70,72$ first occur at indices $3{,}122{,}741$, $3{,}745{,}446$, $39{,}520{,}958$, and $46{,}567{,}520$. General digit sums can arrive out of order; $34$ first occurs at index $3596$ before the first $31$, $32$, or $33$.
