# 127 is an infertility number for West's stack-sorting map

**Theorem.** There is no finite permutation having exactly 127 preimages under West's stack-sorting map.

Defant classified the infertility numbers through 126. The following proof extends that classification by one integer. It uses his Fertility Formula, the discrete polymatroid property of valid compositions, and his classification at excess two. [Colin Defant, *Fertilitopes*, Corollary 2.5, Theorem 3.1, Lemma 5.1 and Theorem 5.3](https://link.springer.com/article/10.1007/s00454-023-00488-y)

## Proof

The empty permutation has a single preimage. Suppose a permutation of positive size $n$ with $k$ descents has fertility 127. Its set $V$ of valid compositions consists of positive integer vectors with $k+1$ coordinates and sum $n-k$. Its fertility equals

$$
\sum_{q\in V}\prod_i C_{q_i},
\qquad C_j=\frac{1}{j+1}\binom{2j}{j}.
$$

Write $x=q-\mathbf{1}$ and $B=V-\mathbf{1}$. The vectors of $B$ have nonnegative coordinates of fixed sum $d=n-2k-1$. Write $w(x)=\prod_i C_{1+x_i}$. We use the one-sided exchange property of the discrete polymatroid $V$, which persists under translation. Given $x,y\in B$ and an index $i$ with $x_i>y_i$, some index $j$ with $x_j<y_j$ satisfies $x-e_i+e_j\in B$.

At least one weight in the sum is odd. Every coordinate of its original composition is at most 5, since $C_6=132$ and the Catalan numbers are nondecreasing. The first five positive-index Catalan numbers are $1,2,5,14,42$. An odd-weight composition therefore has parts 1 and 3. If it has $r$ parts equal to 3, its weight is $5^r$ and $d=2r$. Since $5^4>127$, we need only consider $d=0,2,4,6$.

* At $d=0$ there is exactly one possible vector, of weight 1.
* At $d=2$, Defant's Lemma 5.1 says that a positive fertility is divisible by 4 or has the form $a(4b-2a+3)$ for integers $1\le a\le b$. Since 127 is prime, $a$ must be 1 or 127. The former gives $4b+1$, which is 1 modulo 4. In the latter case the second factor is at least $2a+3>1$.
* At $d=6$ the odd weight is 125. Each other weight is at least $2^6=64$, since $C_{m+1}\ge 2^m$ for $m\ge0$. This bound follows from $C_1=1$ and $C_{j+1}/C_j=2(2j+1)/(j+2)\ge2$ for $j\ge1$. A sum containing 125 cannot reach 127.

It remains to rule out $d=4$. The type of $x$ is the list of its nonzero coordinates in decreasing order. Write $A,B',C,D,E$ for the numbers of vectors of the following five types, respectively.

| Type | $(4)$ | $(3,1)$ | $(2,2)$ | $(2,1,1)$ | $(1,1,1,1)$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weight | 42 | 28 | 25 | 20 | 16 |

The nonnegative integer solutions to $42A+28B'+25C+20D+16E=127$ are

$$
(A,B',C,D,E)\in\{(0,0,3,1,2),\ (1,0,1,3,0),\ (1,1,1,0,2)\}.
$$

Indeed $C$ must be odd and $C\le5$. The choice $C=5$ leaves 2. With $C=3$ the remainder is 52, which forces $A$ even, hence $A=0$, and yields $52=20+16+16$. With $C=1$ the remainder is 102, which forces $A$ odd, hence $A=1$. The remaining 60 is either $20+20+20$ or $28+16+16$.

Suppose first that $4e_i\in B$. For every $j\ne i$ that is positive in some $x\in B$, the vector $3e_i+e_j$ also belongs to $B$. To see this, apply exchange toward $4e_i$ to remove each unit outside $i,j$, then remove all but one unit from coordinate $j$. At every step the only possible receiving coordinate is $i$. In the second count pattern above, the vector of type $(2,2)$ uses some $j\ne i$, yet the pattern allows no type $(3,1)$. In the third pattern a vector of type $(1,1,1,1)$ uses at least three coordinates besides $i$, requiring at least three different type-$(3,1)$ vectors, while the pattern allows just one.

In the first pattern there are three distinct type-$(2,2)$ vectors and exactly one vector of type $(2,1,1)$. Each type-$(2,2)$ vector is determined by its two-element support. If two such supports are disjoint, apply exchange from the first vector toward the second, choosing in turn each of the two positive coordinates of the first as donor. In each resulting vector the other donor coordinate still equals 2, and the selected donor and one receiving coordinate equal 1. The two distinct positions of the surviving 2 give two different type-$(2,1,1)$ vectors, a contradiction.

Thus the three supports meet pairwise. For a pair $\{i,j\},\{i,\ell\}$, exchange from the first vector toward the second must transfer one unit from $j$ to $\ell$. It forces the vector $2e_i+e_j+e_\ell$. This vector uniquely recovers the unordered pair of supports, since $i$ is its unique coordinate equal to 2 and the other two indices are $j,\ell$. The three unordered pairs therefore force three different type-$(2,1,1)$ vectors. This contradicts the count of one and completes the proof. $\square$
