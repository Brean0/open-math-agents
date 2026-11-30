# Period and trailing-zero constraints for zeroless tetranacci

Bryle Morga’s sequence A371916 starts with four ones. Write $R_n=a_n+a_{n+1}+a_{n+2}+a_{n+3}$. The next term $a_{n+4}$ is obtained by removing all zero digits from the decimal expansion of $R_n$. The OEIS entry asks whether the sequence is eventually periodic. Its cached revision 23 records a lower bound for the sum of onset and period. The following restrictions concern every potential cycle and apply without any statistical assumption. The project's base Lean statement is credited to @jarrettbranch. [OEIS A371916](https://oeis.org/A371916) · [Project statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a371916.lean)

* The residues modulo 9 have least period **78** from the start. Every eventual period of the integer sequence is therefore a multiple of 78.
* Every block of **71 consecutive raw sums** contains a multiple of 10. At such a step $a_{n+4}\le R_n/10$.
* If $E$ raw sums in a block of length $L$ are divisible by 10, then $L\le55E+70$. A complete period of length $P$ contains at least $\lceil P/55\rceil$ such steps.

## Why 78

Removing zeros preserves the digit sum and hence the residue modulo 9. Induction gives $a_n\equiv1\pmod3$ for all $n$. Put $b_n=(a_n-1)/3\pmod3$. The first four values vanish and $b_{n+4}=1+b_n+b_{n+1}+b_{n+2}+b_{n+3}$ over $\mathbf F_3$. The reduced generating function is
\[
  \sum_{n\ge0} b_nx^n =
  \frac{x^4}{(1-x)(1-x-x^2-x^3-x^4)}
  =\frac{x^4}{(1-x)^2(x^3-x^2+1)}.
\]
An eventual period $P$ requires this denominator to divide $1-x^P$. The repeated root at 1 forces $3\mid P$. The cubic has no root in $\mathbf F_3$ and hence is irreducible. For a root $\alpha$ in $\mathbf F_{27}$, its norm is $\alpha^{13}=-1$. As $\alpha$ lies outside $\mathbf F_3$, its order is 26, giving $26\mid P$. Conversely, the denominator divides $1-x^{78}$ and the numerator has smaller degree than the denominator. This gives period 78 from index zero. The Lean proof independently checks a cyclic residue word of length 78 against the original recurrence and verifies that the four initial 1's occur at just one phase.

## Why 71

Every term is positive and ends in a nonzero digit. The most recent four units digits form a state $(a,b,c,d)$ in $\{1,\ldots,9\}^4$. If $e=(a+b+c+d)\bmod10$ is nonzero, the next units digit is exactly $e$: deleting internal zeros leaves the final digit intact. If $e=0$, the raw sum is a multiple of 10. Until that event the digit trajectory is deterministic. All 6,561 states encounter such an event within 71 transitions. Starting at $(1,7,9,7)$, the first event occurs on transition 71, so this bound is sharp for the units-digit model. The proof does not require that this state occurs in A371916.

## Why 55

Call a digit state an event state when its four digits sum to zero modulo 10. There are 657 event states. From any such state, allow each of the nine possible nonzero next digits, then follow the deterministic transitions until the next event. This gives 5,913 directed edges. An edge $u\to v$ has weight $g$ equal to the number of transitions separating the two events.

Assign the event potential $D=12$ to $1379,3917,7193,9731$, $D=6$ to $5113,5339,5771,5997$, and $D=16$ to $5131,5393,5717,5979$. Here four digits denote an ordered state. Put $D=0$ at all remaining event states. Checking the 5,913 edges gives
\[
  g\le 55+D(v)-D(u).
\]
For an arbitrary state $x$, follow its forced steps for $h$ transitions to the first event state $v$ and let $\Phi(x)=D(v)-h$. Its range is $[-54,16]$. Every transition $x\to y$ satisfies $1\le55\mathbf1_{\{x\text{ is an event}\}}+\Phi(y)-\Phi(x)$. Summation gives $L\le55E+70$ on an arbitrary block. Over a complete period the endpoint potentials agree and $P\le55E$. In the units-digit model the cycle $5979\to5393\to5131\to5717\to5979$, using new digits $6,2,4,8$ respectively, has gap 55 on all four edges. Thus units information alone cannot improve the asymptotic frequency $1/55$.

## Verification and scope

`Modular.lean`, `Units.lean`, and `Density.lean` use the project's exact definition. The Lean kernel checks all three assertions, including the interval and complete-period counts, with only its standard axioms. The self-contained `units_density.py` verifies the finite graph and its optimal frequency using Python's standard library. From a project mathlib environment compile the original statement as module `OMAStatements.S_oeis_a371916`, then compile `Modular.lean` followed by `Units.lean` and `Density.lean` with both module directories on `LEAN_PATH`. Run `python3 units_density.py` to replay the graph calculations.

These results leave open whether a four-term state actually repeats. In particular, a forced trailing-zero deletion contracts one raw sum; the other three state entries persist, and the intervening sums can grow.
