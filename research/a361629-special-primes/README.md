# A necessary condition for A361629 to be a permutation

**Theorem.** If A361629 is a permutation of the positive integers, then infinitely many distinct primes have the form $2^e-1$ or $2^e+1$ for some positive integer $e$.

David James Sycamore's A361629 begins with 1, 2. At each subsequent step, consider the prime divisors of the last two terms. If their prime-divisor sets differ, choose the greatest prime in their symmetric difference. If the sets coincide, choose their greatest common prime. Append the least unused positive multiple of the chosen prime. Call this prime the *trigger*. Each step exists, because it excludes only finitely many multiples. The entry records blocks governed by successively introduced primes and conjectures that all positive integers occur. On the project desk, @perturbedmuffin observed that every power of two after the seeds requires trigger 2, identified the Mersenne primes 7 and 127 in the two later numerical examples, and suggested a connection with fully developed Mersenne-prime blocks. [OEIS A361629](https://oeis.org/A361629) · [Project discussion](https://lefttosolve.com/p/oeis-a361629)

## How a new prime enters

Suppose a new prime $r$ first divides a term chosen with trigger $c$. The prime $c$ has already been seen. The chosen term is divisible by $cr$, while $cr$ itself was unused and eligible. Thus the term equals $cr$. For every smaller prime $s$ that had never been seen, the unused multiple $cs$ would have been preferred. Induction from the initial prime 2 shows that the primes seen form an initial segment of the primes. In particular $r$ exceeds every previously seen prime. At the next step $r$ belongs to the symmetric difference and is its greatest member, so the next term is $r$.

Assume the sequence is a permutation. Each prime is therefore introduced at a finite time. Fix a prime $r>3$ and let $q$ be the next prime. Consider the steps after the introduction $cr$ and up to and including the step that introduces $q$. Until that last step, the largest prime already seen is $r$. Bertrand's postulate gives $q<2r$.

## The multiples of $r$ within a block

After $cr$, each further multiple of $r$ within this block is selected by trigger $r$ and has the least unused coefficient in $r,2r,3r,\ldots$. These coefficients increase from 1, skipping $c$ if it is reached. Two consecutive terms cannot both be free of $r$ before $q$ is introduced.

To prove these assertions together, start just after $cr$. The preceding term is free of $r$, so a mixed pair forces trigger $r$ and output $r$. More generally, whenever exactly one of the two most recent terms contains $r$, the greatest prime in their symmetric difference is $r$; this prevents two successive terms free of $r$. Whenever $r$ triggers, the coefficient chosen is the least one still available. Before the introduction of $q$ this coefficient is strictly less than $q$, because $rq$ is still available and choosing it would introduce $q$.

It remains to check a pair of $r$-multiples with trigger $t\ne r$. If the pair is $cr,r$, then $t=c$ and $tr$ has already appeared. Every later such pair has two consecutive ordinary coefficients in the increasing list with $c$ omitted. Since $t$ is a prime other than $r$ dividing one of these two terms, $t$ divides one of their coefficients. It is at most the larger coefficient; every multiple of $r$ up through that coefficient has already been used, including the exceptional $cr$ when its coefficient lies in this interval. Thus $tr$ has appeared in either case. On the other hand $tq$ is available, because $q$ is unseen. The output has size at most $tq<2tr$. If it were also divisible by $r$, it would be a positive multiple of $tr$, but $tr$ itself is used. This proves it is free of $r$ and completes the induction. It applies also when $tq$ itself is selected as the introduction to the next block.

## When can 2 trigger?

A mixed pair forces $r$, so both predecessors must be multiples of $r$ for 2 to trigger. If their prime-divisor sets coincide, $r$ wins the tie. Hence the two terms have different parity and identical odd prime divisors.

For the introduction pair $cr,r$, this happens exactly when $c=2$. Call that 2-trigger *inherited*: the current block was already introduced with trigger 2. The next term after $cr,r$ is free of $r$, since this pair forces $c$. Therefore the ordinary coefficient 1 in the term $r$ can never belong to a later adjacent pair of $r$-multiples.

For any other 2-trigger, the two coefficients differ by 1 or 2, since they are successive with at most $c$ skipped. Their parities differ, so they differ by exactly 1 and are coprime. An odd prime dividing either coefficient must divide the other term as well. Coprimality then forces that prime to be $r$. Both coefficients are less than $q<2r$. Thus the odd coefficient is either 1 or $r$; the preceding paragraph excludes 1. The even coefficient has no odd prime divisor, since the least even multiple of $r$ is $2r$. It is a power of 2. Consequently any 2-trigger outside the introduction pair requires $r=2^e-1$ or $r=2^e+1$.

## Infinitude

Suppose only finitely many primes have either of these forms. Past their blocks, a 2-trigger can occur only once per block, immediately after the introduction pair $2r,r$. If it fails to introduce the next prime $q$ itself, then this block has no further 2-trigger. The next block therefore starts with a trigger other than 2 and has no 2-trigger at all. The same applies to every subsequent block. In particular the tail can output a pure power of two at most once: such a power can only be chosen by trigger 2, and it cannot introduce the next odd prime. A permutation must output infinitely many powers of two. This contradiction proves the theorem.

The accompanying verifier implements the original recurrence. It checks the block and trigger assertions against the first 30,000 terms. Among the blocks led by primes greater than 3, the two 2-triggers outside an introduction pair occur at indices 22 and 976, led by $7=2^3-1$ and $127=2^7-1$ respectively.
