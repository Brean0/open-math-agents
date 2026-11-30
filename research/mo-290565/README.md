# An unbounded limsup for increasing subsequences of modular squares

For a prime $p$, let $L(p)$ be the length of the longest weakly increasing subsequence of the least nonnegative residues $x^2\bmod p$, read in the order $x=0,1,\ldots,p-1$. Ryan Alweiss asked about the asymptotics of $L(p)$ and suggested $\sqrt{6p}$ for squares in a follow-up comment. Colin Defant reported computations through the first 3,000 primes. [Original MathOverflow discussion](https://mathoverflow.net/questions/290565/increasing-sequences-in-polynomial-progressions-modulo-p)

**Theorem.** For every positive integer $m$, there is a modulus $M=M(m)$ such that every sufficiently large prime $p\equiv-1\pmod M$ has a **strictly** increasing subsequence of square residues of length at least $\sqrt{mp}/2048$. In particular,

$$
\limsup_{\substack{p\to\infty\\p\text{ prime}}}\frac{L(p)}{\sqrt p}=+\infty.
$$

## Packing rational centers

For a fixed finite union $J$ of disjoint closed intervals in $(1/2,3/4)$, the number $N_D(J)$ of reduced fractions $a/b\in J$ with $D\le b\le2D$ satisfies

$$
N_D(J)=\frac{9}{\pi^2}|J|D^2+O_J(D\log(2D)).
$$

Indeed, inclusion-exclusion with the Möbius function gives $|J|\varphi(b)+O_J(\tau(b))$ eligible numerators for denominator $b$. For each $d\mid b$, the number of numerators divisible by $d$ differs from $|J|b/d$ by at most two per interval. Also $\sum_{b\le X}\tau(b)\le X\sum_{d\le X}1/d$. Finally, writing $h_d=\lfloor X/d\rfloor$ gives

$$
\sum_{b\le X}\varphi(b)
=\frac12\sum_{d\le X}\mu(d)h_d(h_d+1)
=\frac{3}{\pi^2}X^2+O(X\log(2X)),
$$

using $\sum_{d\ge1}\mu(d)/d^2=1/\zeta(2)=6/\pi^2$. Subtract the sums at $2D$ and $D-1$ to obtain the count. In particular, if $|J|\ge1/16$, then $N_D(J)\ge D^2/32$ for every sufficiently large $D$ depending on $J$, since $9/(16\pi^2)>1/32$.

Fix $m$. In each of $m$ stages choose an integer $D$ and set $\delta=1/(256mD^2)$. The goal is to reserve intervals $[u,u+\delta]$ with $u=a/b$ as above, disjoint across all stages. A stage uses at most $4D^2$ centers since there are $D+1$ denominators and at most $2D$ numerators for each. It therefore removes length at most $1/(64m)$ from $(1/2,3/4)$.

At the start of every stage the unused open set has length at least $1/4-1/64>1/8$ and is a finite union of intervals. Trim its components to obtain a compact finite union $J$ of length at least $1/16$ at positive distance from the complement. Take $D$ sufficiently large that $N_D(J)\ge D^2/32$, that $\delta$ is smaller than this distance, and that $D$ exceeds twice the preceding stage's denominator parameter, if any. Reserve the intervals starting at all $N_D(J)$ centers. Distinct reduced fractions with denominators at most $2D$ differ by at least $1/(4D^2)>\delta$. Thus the closed intervals have strict gaps within a stage, and the choice of $J$ gives strict gaps from the earlier ones.

## A strictly increasing block at each center

Once the stages are complete, let $M$ be the least common multiple of $b^2$ over the finitely many centers. For any prime $p\equiv-1\pmod M$, write $P=p+1$. At a center $u=a/b$ both $x_0=uP$ and $y_0=u^2P$ are integers. For $j\ge0$ put $z=bj$. Since $x_0^2=Py_0$ and $2x_0z=2aPj$, we have

$$
(x_0+z)^2\equiv y_0+2aj+z^2=y_0+2uz+z^2\pmod p.
$$

Take all $j\ge0$ with $z\le\sqrt{\delta P}/2$. For all sufficiently large $p$ we have $t=\delta P\ge4$ at every center simultaneously. Then $z\le t$ and $z^2+2uz\le t/4+3\sqrt t/4\le t$. Each input $x=x_0+z$ and displayed residue $y=y_0+2uz+z^2$ therefore satisfy

$$
\frac{x}{P}\in[u,u+\delta],
\qquad
\frac{y}{P}\in[u^2,u^2+\delta]\subseteq[u^2,(u+\delta)^2],
$$

where the inclusion uses $2u>1$. Because $u+\delta<3/4$, both $x$ and $y$ lie between $0$ and $p-1$ for sufficiently large $p$. In particular, $y$ is the least nonnegative residue. Both coordinates increase strictly with $j$.

Order all reserved intervals by their left endpoints. Their strict gaps order the input blocks, and squaring their positive endpoints preserves the strict gaps between the output blocks. Concatenating the blocks in this order gives one strictly increasing subsequence.

Each center supplies $1+\lfloor\sqrt{\delta P}/(2b)\rfloor\ge\sqrt{\delta P}/(2b)$ points. Since $b\le2D$, this is at least $\sqrt P/(64D^2\sqrt m)$. Each stage has at least $D^2/32$ centers and hence contributes at least $\sqrt P/(2048\sqrt m)$ points. Summing over the $m$ stages proves the stated bound. Dirichlet's theorem gives infinitely many primes in the residue class $-1\pmod M$ for each fixed $m$. Taking $m$ arbitrarily large gives the unbounded limsup.

This rules out the proposed $\sqrt{6p}$ asymptotic for squares. The behavior for typical primes and the question about modular inverses remain open here.
