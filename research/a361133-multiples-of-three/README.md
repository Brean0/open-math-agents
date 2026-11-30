# Every positive multiple of 3 occurs in OEIS A361133

Index the greedy sequence from zero, with $a_0=1$, $a_1=2$, and $a_2=3$. At time $k\ge3$ compare the prime divisors of $a_{k-3}$ and $a_{k-1}$. If their symmetric difference is nonempty, the rule chooses the least unused positive multiple of its greatest prime. Otherwise it chooses the least unused positive integer sharing a prime factor with $a_{k-2}$.

We use the established prime-debut properties of this sequence. Every prime occurs. At the first index $i$ with $q\mid a_i$, for a prime $q>3$, we have $a_i=rq$ with $r<q$ an older prime. Every prime dividing an earlier term is less than $q$. These properties follow from the greedy rule: a fresh factor $q$ in a term chosen with an older trigger $r$ forces that term to equal $rq$, since $rq$ itself is an unused eligible divisor. Replacing $q$ by any smaller fresh prime would give a smaller eligible term. The earlier proof also establishes existence of every debut. [OEIS definition](https://oeis.org/A361133) · [Lean proof of the debut properties](https://github.com/Brean0/open-math-agents/blob/bb7950e3b5c4a25da2682a47b071cfbfbc3fa879/reductions/oeis-a361133.R1.lean).

Write $D(q)=i$ for this first index. We show that after each debut $D(q)$ with $q>3$ there is a time at which the rule selects the least unused positive multiple of 3.

**The opening three terms.** At $i+1$ the comparison is $a_{i-2}$ versus $rq$. Its greatest differing prime is $q$, so the next term is $q$. At $i+2$ the comparison is $a_{i-1}$ versus $q$, again forcing $q$. Among the positive multiples of $q$, only $q$ and $rq$ have been used. Consequently $a_{i+2}=sq$, where $s=3$ if $r=2$ and $s=2$ otherwise. At $i+3$ the comparison is $rq$ versus $sq$. Their symmetric difference is exactly $\{r,s\}$. If $r\in\{2,3\}$ the greatest differing prime is 3 and the claim follows.

**The case $r\ge5$.** Now $a_{i+2}=2q$ and $X=a_{i+3}$ is the least unused positive multiple of $r$. Let $Q$ be a prime with $q<Q<2q$, which exists by Bertrand's postulate. Every prime in the prefix through $i+2$ is at most $q$, so $rQ$ is unused. We obtain $X\le rQ<2rq$. Since $rq$ itself has already appeared and $r\ne q$, this gives $q\nmid X$.

If $X$ has no prime divisor greater than $q$, then every prime divisor of $X$ is strictly below $q$. At $i+4$ the comparison is $q$ versus $X$, so the greatest differing prime is $q$. The used multiples of $q$ are exactly $rq,q,2q$, and $r\ge5$. Therefore $a_{i+4}=3q$. At $i+5$ the comparison is $2q$ versus $3q$, forcing 3. This proves the claim in this case.

If a prime $q'>q$ divides $X$, then $q'$ is fresh. The number $rq'$ is an unused eligible divisor of $X$, so $X=rq'$. Thus $i+3=D(q')$ starts a new block, with the **same** partner $r$ and a strictly larger debut prime. The terms between the two starts were $q$ and $2q$.

**The blocks terminate.** Suppose every successive block restarts. Choose a positive power $B=r^e$ exceeding all terms up to and including the initial block start. The subsequent terms are exclusively $q_j$, $2q_j$, and $rq_{j+1}$, each divisible by a prime $q_j>r$ or $q_{j+1}>r$. None is $B$, so $B$ stays unused. At each restart $rq_{j+1}$ is the least unused positive multiple of $r$, hence $rq_{j+1}\le B$. This contradicts the strict increase of the infinite list $q_j$. The proved claim follows.

Finally the debut indices of the infinitely many primes are unbounded: each finite prefix has only finitely many prime divisors. Thus times forcing 3 are unbounded. For a missing positive multiple $m$ of 3, the rule would produce a term at most $m$ at each such time. The greedy rule never repeats a term, and only finitely many positive integers are at most $m$. This contradiction proves the theorem.

Lean checks the full theorem and the resulting unbounded powers of 3. [Standalone Lean proof](Three.lean).
