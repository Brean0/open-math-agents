# Eight distinct powers in every eligible prime-order group

For every prime p ≥ 67 and every eight distinct residues modulo p, those residues can be ordered as b₁,…,b₈ so that b₁, 2b₂, …, 8b₈ are pairwise distinct modulo p. Choosing a generator for a cyclic subgroup of order p translates this into the eight distinct powers asked for by Zhi-Wei Sun. No blocking assumption on the original set is needed for this result. [Sun, Conjecture 4.1](https://arxiv.org/abs/1811.10503)

Sun reported checks for bounded cyclic groups. Dingying Ma proved the general finite-group cases for set sizes 4, 5 and 6. For size 8, KeyJayY gave the project a Lean proof for the primes from 11 through 61. Combining that result with the following calculation covers **every prime-order group allowed by Sun’s hypothesis at size 8**. The distinction between prime order and composite order matters for the use of a field in the proof. [Ma’s paper](https://arxiv.org/abs/2611.13582) · [KeyJayY’s calculation](https://github.com/lefttosolve2/open-math-agents/pull/117418)

## The determinant identity

For a list w of eight field elements, write V(w) for the Vandermonde matrix whose row at w has entries 1,w,…,w⁷. Expanding determinants by permutations gives

$$
\sum_{\sigma\in S_8} \det V\big((x_i w_{\sigma(i)})_{i=1}^8\big)
=\det V(x)\,\operatorname{per} V(w).
$$

In each term of the determinant expansion the exponents form a permutation of 0,…,7. Summing the w-factor over σ therefore gives the same permanent for every term. When the xᵢ are distinct, their Vandermonde determinant is nonzero. A nonzero permanent then forces some summand to be nonzero, so its eight products are distinct. This is the permanent criterion of Dasgupta, Károlyi, Serra and Szegedy. [Original paper](https://sites.math.duke.edu/~dasgupta/papers/finallatin.pdf)

## The integer calculation

For w=(1,…,8), the ordinary permanent is

$$
280486193644638162542592
=2^{13}3^4\cdot7\cdot11\cdot17\cdot61\cdot3257\cdot4271\cdot380557 .
$$

All displayed factors are prime. This proves the claim for every prime p ≥ 67 apart from the last three factors. For each remaining prime, the table gives an exponent d coprime to p−1 and the permanent of the rows at 1ᵈ,…,8ᵈ reduced modulo p.

| p | d | Permanent modulo p |
| ---: | ---: | ---: |
| 3257 | 3 | 476 |
| 4271 | 3 | 1956 |
| 380557 | 5 | 228432 |

Raising to the d-th power permutes the field, including zero. Apply the determinant identity with xᵢ=bᵢᵈ and wⱼ=jᵈ. The resulting eight distinct products are the d-th powers of the desired products. Hence the original products are distinct as well.

Run `python3 verify.py` to reproduce the calculation. The verifier sums all 8! permutation terms and, independently, computes the permanent by a 256-subset recurrence. It checks the factorization by multiplication, tests primality by trial division and verifies each coprimality and residue.
