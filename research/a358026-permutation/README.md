# Every positive integer occurs in OEIS A358026

**Theorem.** The sequence A358026 is a permutation of the positive integers.

David James Sycamore defines the sequence with initial terms 1, 2, 3. Given the latest two terms $i,j$, the next term is the least unused positive integer allowed by the following rule. In case A, $i,j$ are coprime and the output must share a prime factor with each. In case B, they have a common factor and every prime factor of $j$ divides $i$. In that case, the output must be coprime to both. In case C, they have a common factor and the output must be divisible by some prime dividing $j$ but not $i$. The OEIS entry also asks whether prime terms appear in increasing order. [OEIS A358026](https://oeis.org/A358026)

Each step has an eligible unused number. Cases A and C admit arbitrarily large multiples of a fixed eligible integer, and case B admits arbitrarily large primes. All terms after the initial 1 therefore exceed 1, and no term repeats. In particular, for each fixed bound $b$, every sufficiently late term exceeds $b$.

### Case B occurs infinitely often

A coprime pair of successive terms can only arise when the second was produced by case B, apart from the initial pairs. If B eventually stops, A eventually stops too. Suppose all sufficiently late steps are C. The resulting tail cannot involve just a finite set of primes: choose a prime $Q$ outside all the primes ever seen. At a C step with eligible prime $r$, the unused $rQ$ is a candidate. If only finitely many $r$ occur, this bounds every output in the tail, contradicting distinctness.

Consider a C step that introduces a new prime $q$. If $r$ is a prime justifying its selection, $r$ divides the preceding term and $q$ does not. The chosen term is exactly $rq$, since this unused eligible number divides it. For the pair formed by that preceding term and $rq$, the only prime in the latter but not the former is $q$. The next term is therefore $q$. The pair $rq,q$ requires B, a contradiction.

### All prime powers occur

Suppose $p^e$ is missing, and consider the tail where all terms exceed it. A run of terms divisible by $p$ cannot begin in this tail. Indeed, suppose $p$ does not divide $i$ but divides the next term $j$. If $i,j$ have a common factor, the rule for the following term is C and $p^e$ is eligible. If $i,j$ are coprime, the step selecting $j$ was B. Since its output is divisible by $p$, both inputs of that B were coprime to $p$; therefore $p^e$ was eligible there. Either event requires an output at most $p^e$.

Thus eventually all terms are divisible by $p$, or eventually none are. The first possibility is incompatible with infinitely many B outputs, each coprime to the preceding term. In the second, $p^e$ is eligible at every late B, another contradiction. The case $e=0$ already holds in the initial term.

### All positive integers occur

Suppose $m$ never occurs. Let $F$ be its set of prime divisors, and consider only terms after the last value at most $m$. For each term $v$ record the set of primes in $F$ dividing $v$.

If successive terms $i,j$ are not coprime, the recorded set for $j$ is contained in the set for $i$. A new prime from $F$ would make $m$ eligible in case C at the next step. Thus recorded sets can only lose primes between one B output and the next.

At a late B with inputs $i,j$, the recorded set for $i$ is nonempty. Otherwise $j$ would also be coprime to $m$, since all its prime factors divide $i$, and $m$ would be an eligible output. The B output $z$, coprime to $i$, therefore misses at least one prime in $F$.

The recorded set for $z$ is also nonempty. Otherwise all terms from $z$ through the inputs to the next B would have empty sets, by the containment property. The next B exists and cannot occur immediately after this B, since $j,z$ are coprime. Its first input must have nonempty recorded set, a contradiction. We conclude that every sufficiently late B output has a prime in $F$, and that **every sufficiently late term misses at least one prime of $F$**.

Choose a prime $q>m$. Arbitrarily large powers of $q$ occur, by the preceding result. A late pure $q$-power cannot be a B output because it shares no prime with $m$. It cannot be an A output because the coprime inputs to A cannot both have $q$ as a divisor. It must be a C output with $q$ eligible. At such a step every smaller positive multiple of $q$ has already occurred, since it would also have been eligible. The unbounded powers prove that every positive multiple of $q$ occurs. This includes infinitely many multiples of $qm$, contradicting the conclusion that every sufficiently late term misses a prime divisor of $m$.

This proves surjectivity, and distinctness proves the permutation assertion. The argument leaves the order of the prime terms as a separate question.

[Lean proof for the project’s exact sequence](Permutation.lean) · [Kernel verification](Permutation.log).
