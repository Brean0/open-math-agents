# The order in which new prime divisors appear in A384503

Let a prime *debut* at the first term it divides. In David James Sycamore's greedy sequence, a debuting prime is always the smallest prime that has never divided a term. At most one prime can debut at a step. These facts concern the order of factors. Whether the singleton terms that are prime occur in increasing order is part of Sycamore's conjecture. [OEIS A384503](https://oeis.org/A384503)

Take a history ending in the consecutive terms i, j with i > 1. Write k for the greedy next term and suppose a fresh prime p divides k.

* If i and j share a factor, k is the least unused positive integer coprime to j. The number p is fresh and coprime to j, so k ≤ p. Because p divides k, k = p. Any smaller fresh prime would have been eligible as well.
* If i and j are coprime, k must share a factor with i. Take a prime r dividing their common divisor gcd(i,k). The prime p is fresh, so r and p are distinct. The number rp divides k, is unused and is eligible. By minimality, k = rp. If a smaller prime q had never divided a preceding term, rq would have been unused, eligible and smaller.

The initial terms 1, 2, 3 satisfy the conclusion directly. At subsequent steps the argument covers both branches. In the semiprime case the previous appearance of r also shows that no second prime debuts in the same term.

The Lean file imports the project's statement for A384503 and proves these claims about its actual greedy next-term function. With the project's cached Mathlib and import module available, run Lean on FreshPrime.lean. The axiom audit in checked.txt gives the dependencies of all three theorems.

The earlier project desk argument of @i-kacba treats the permutation part of the conjecture. The new result here identifies which first occurrences can still pose a problem for the ordering of singleton primes. [Project desk](https://lefttosolve.com/p/oeis-a384503)
