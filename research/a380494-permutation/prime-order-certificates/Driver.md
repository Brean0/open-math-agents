# Which previous drivers could produce a prime-order inversion?

Write S(x) for decimal digit sum. A term produced by driver d is the least unused positive multiple of d. Consider the prefix before the first term with digit sum s. If this prefix contains a term y with S(y)>s, let d be the driver that selected y.

**Theorem.** For s sufficiently large, d has a divisor e satisfying
$$
e=s/2+O(\sqrt{s\log s}).
$$
Moreover d equals e or 2e. Thus an inversion in which a larger prime precedes the prime p=s+1 requires the driver that selected the larger prime's predecessor to be in one of these two ranges. In the second range that driver is even. All constants are absolute.

**Bounds on the prefix.** The [decimal threshold argument](https://github.com/Brean0/open-math-agents/blob/e4ae776824ae554885e0545f171c4d11fe6ad8b3/research/a380494-permutation/PrimeOrder.md) for s≥100 uses K=ceil(s/9)+4 digits(s)+8. By the first term W≥10^K, some term has digit sum s, and W<10^K+9K+1<10^(K+1). Thus all terms before the first digit sum s have at most m=K+1 digits, and every driver selecting them is at most D=9m+1. Here m=s/9+O(log s), and 10^m ≤ C 10^(s/9) s^4 for an absolute constant C. Meanwhile S(y)>s implies y≥10^(s/9−1).

**Counting multiples that require a divisor of d.** Every positive multiple of d at most y has appeared by the selection of y. In particular this includes dℓ for each prime D<ℓ≤y/d. The driver that selected dℓ is at most D and divides dℓ, hence divides d. Distinct selected terms have distinct predecessor indices, and the terms at those indices are distinct. Consequently at least π(floor(y/d))−π(D) of the previously used numbers have digit sum e−1 for some divisor e of d.

For completeness, π(X) is at least cX/log X for all large X. Indeed, for n=floor(X/2), each prime power dividing the central binomial coefficient contributes at most 2n in total for its prime: each floor difference in the valuation formula is 0 or 1. Hence (2n)^π(2n) ≥ binom(2n,n) ≥ 4^n/(2n+1). Applying the estimate with y≥10^(s/9−1), d≤D=O(s), and log y=O(s) shows that the number of these predecessors is at least c′ 10^(s/9)/s² for all large s.

**Digit sums outside the central range.** Each integer below 10^m occurs exactly once among the m-digit strings padded with leading zeros. If U is a uniform digit, E exp(t(U−4.5)) ≤ cosh(4.5t) ≤ exp(81t²/8), by the chord bound for the exponential on the interval and the power series for cosh. Independence and the exponential Markov inequality give at most
$$
2\cdot 10^m\exp(-2u^2/(81m))
$$
strings with digit sum outside [4.5m−u,4.5m+u]. For sufficiently large s we have m≤s/8. Taking u=6 sqrt(s log s), with natural logarithm, makes the exponential factor at most s^(−64/9). This makes the count smaller than c′ 10^(s/9)/s². This bound counts every outlying string at once, irrespective of its driver. At least one of the required predecessors therefore has |(e−1)−4.5m|≤u. As 4.5m=s/2+O(log s), this proves the divisor estimate. Finally d/e is a positive integer less than 3 for sufficiently large s, using d≤s+O(log s).

The counting step also works with cofactors all of whose prime factors exceed D. Those give stronger finite arithmetic tests. The asymptotic conclusion here permits close prime inversions and by itself leaves that case open.
