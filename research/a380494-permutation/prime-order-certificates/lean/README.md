# A finite certificate for prime order in A380494

**97 precedes every larger prime in A380494.** Lean verifies this unconditional conclusion as `DigitMultiple.Certificate.ninety_seven_before_every_larger_prime` in `Instance97.lean`. The kernel checks every row in the 98-row certificate. `Instance97.log` lists only `propext`, `Classical.choice` and `Quot.sound`.

Given finite arithmetic data for a target prime, `Certificate.lean` proves that every prime occurring earlier in A380494 belongs to a specified finite set. The sequence uses the canonical project recurrence as formalized by Sudharsan Rajendiran. The wrapper `DigitMultiple.x i` denotes its term at index `i+1`. The project’s conjecture concerns the order of all primes. [OEIS A380494](https://oeis.org/A380494)

A driver is one plus a term’s decimal digit sum. If driver $d$ selects a number at least $L$, every positive $d$-multiple up to $L$ has already appeared, including the new term. A direct witness uses one of those multiples whose driver is the target $p$. An indirect witness gives a set of those multiples with common driver $e$, and an $e$-multiple $V$ with driver $p$. Before the first occurrence of driver $p$, every successor to a member of the set has to be a distinct positive $e$-multiple below $V$. The most recent term might still lack its successor. Sending that term to zero, and sending every other member to its successor divided by $e$, gives an injection into $\{0,\ldots,V/e-1\}$. Thus more than $V/e$ members rule out the crossing. The row for $d$ then checks every smaller $d$-multiple to close the induction on drivers.

For $p=97$ the allowed drivers are the integers from 2 to 100 with 97 removed. The 98 rows come from the finite [numerical certificate](../continued-sequences/Certificate.md). Each row uses one exact histogram of all integers from zero through its cutoff $L$. Base $B=2^{48}$ exceeds $L+2$, so multiplicities can be recovered as ordinary digits. For a row with driver $d$, the summand for a number $n$ is

$$B^{S(n)+128(n\bmod d)},$$

where $S(n)$ is its decimal digit sum. All cutoffs have fewer than $10^{14}$ candidate integers, so $S(n)\le126$. Exponents therefore distinguish both digit sum and residue. Reducing modulo $B^{128d}-1$ makes multiplication of these packed sums cycle through residues modulo $d$. `Histogram.lean` proves a 14-stage decimal recurrence by splitting $n=10u+v$. `Coefficient.lean` proves that the $s$-th base-$B$ digit returns the exact number of residue-zero terms of digit sum $s$. `Rows97.lean` converts the resulting counts, witness divisibilities and digit sums into the mathematical rows required by the greedy-sequence theorem. All integer operations have arbitrary precision.

From a checkout of the project's pinned formal-conjectures dependency with its mathlib cache installed, set OMA_FC to that checkout and run the verifier in this directory. It builds all modules in a temporary directory. The two canonical project modules are included verbatim.

```sh
OMA_FC=/path/to/formal-conjectures sh verify.sh
```
