# A forced predecessor in the decimal concatenation sequence A341037

In [OEIS A341037](https://oeis.org/A341037), the successor of $x$ is the smallest unused positive integer $y$ such that the decimal concatenation of $x$ and $y$ leaves remainder $x$ modulo $x+y$. The initial value is 1. It is open whether every positive integer appears.

**Theorem.** For each positive integer $m$ with $d$ decimal digits, put $F(m)=m(10^d-3)$. This is the largest possible predecessor of $m$, and $m$ is the smallest legal successor of $F(m)$. Consequently, if $F(m)$ appears, then $m$ has appeared already or is selected on the next step. An omitted value would force every term of its strictly increasing orbit $m,F(m),F(F(m)),\ldots$ to be omitted.

**Proof.** Let $e$ be the number of decimal digits of $y$. Since $x<x+y$, the remainder requirement is precisely the congruence $x10^e+y\equiv x\pmod{x+y}$. Substituting $x\equiv-y$ gives the equivalent divisibility condition
\[
 x+y \mid y(10^e-2).
\]
The dividend is positive, so $x\le y(10^e-3)=F(y)$. Equality gives a legal predecessor since then $x+y$ equals the dividend. The function $F$ is strictly increasing on positive integers. If $0<y<m$, then $F(y)<F(m)$, so the upper bound rules out a transition from $F(m)$ to $y$. The rule therefore selects $m$ if it is still unused. Applying the contrapositive repeatedly gives the omitted orbit.

The greedy sequence continues indefinitely. For fixed $x$, take any sufficiently large $d$ and let $y=10^d-2-x$. Then $y$ has $d$ digits and $x+y=10^d-2$, which divides $y(10^d-2)$. This gives arbitrarily large choices at every step.

An exact calculation generated 100,000 distinct terms and reproduced all 56 values displayed in the OEIS entry. The largest computed value was 85,173,685. Every integer from 1 through 420 appeared, and 421 was absent from this prefix. At positions 43 and 44 the forced transition is $56\to8$. The computation is independent of the proof above.
