# Every prime divides infinitely many terms of A361321

For the greedy sequence of squarefree nonprimes defined by Scott R. Shannon, Rémy Sigrist and N. J. A. Sloane, every prime divides infinitely many terms. This proves a necessary condition for the [A361321 permutation conjecture](https://oeis.org/A361321). Whether every squarefree composite occurs as a term remains open.

Write $c,b$ for two successive terms. The next term is the smallest unused squarefree nonprime $x$ with $\gcd(x,b)>1$, $\gcd(x,c)=1$, and $x\nmid b$. Initially $c=1$ and $b=6$. Since $b$ is squarefree and $b\nmid c$, some prime divisor of $b$ does not divide $c$. Multiplying this divisor by a prime never seen previously produces an eligible $x$. Thus the construction continues indefinitely and by its rule the terms are distinct. Infinitely many primes must be introduced, because a fixed finite set of primes supports only finitely many squarefree integers.

## What happens when a new prime appears

Suppose a term after the seeds is divisible by a previously unseen prime $q$. Let $r$ be the least prime divisor of $b$ that does not divide $c$. The term must be $rq$. Indeed, it has some prime factor in common with $b$, that factor is at least $r$, and it differs from $q$. So the term is at least $rq$. Conversely, $rq$ itself is eligible and unused. In particular only one new prime is introduced at such a step. Replacing $q$ by any smaller unseen prime would be an eligible improvement, so new primes are introduced in increasing order after the seeds.

The following term is $qs$, where $s$ is the least prime different from $q$ that does not divide $b$. Coprimality with $b$ rules out $r$, so the new term must use $q$ to meet $rq$. Since it is squarefree and composite it has another prime factor at least $s$. Conversely, $qs$ has never appeared, because the only earlier term containing $q$ was $rq$ and $s\ne r$. It is eligible.

## A contradiction to finite occurrence

Suppose a prime $p$ occurs in only finitely many terms. Let $S$ be the finite set of primes $r$ for which $rp$ ever occurs as a term. Consider a new prime $q>p$ introduced sufficiently long after the last term divisible by $p$, with adjacent terms as above. In particular $p$ divides neither $b$ nor $c$.

If $r\notin S$, then $rp$ has never appeared. It meets $b$ in $r$, is coprime to $c$, and cannot divide $b$ since $p\nmid b$. It would be an eligible smaller choice than $rq$. Consequently $r\in S$ at every sufficiently late introduction. Also $s\le p$ because $p$ is one of the available choices in the definition of $s$. In fact $s<p$, since the term $qp$ cannot occur after the last occurrence of $p$. When $p=2$ this already gives a contradiction.

Choose a fixed prime $L>p$ outside $S$ and outside the primes dividing any of the finitely many past multiples of $p$ in the sequence. For every sufficiently late fresh prime $q>L$, consider the step after $rq,qs$. The product $spL$ is squarefree, unused, and shares $s$ with $qs$. Its factors all differ from $r$ and from $q$, so it is coprime to $rq$. It does not divide $qs$ since $p\nmid qs$. It is therefore eligible. The chosen term at this step is at most $spL\le p^2L$.

This uniform bound applies at infinitely many distinct positions. A sequence of distinct positive integers has only finitely many terms at most $p^2L$, a contradiction.
