# A zero deletion in every 36 transitions

Take four arbitrary positive integers as starters. For the recurrence that adds its four preceding terms and deletes all decimal zeros, **every 36 consecutive transitions include an effective deletion**. This detects internal zeros as well as trailing ones.

To prove it, suppose a block of 36 transitions has no deletion. Number the four terms immediately before the block $u_0,\ldots,u_3$. Until $u_{39}$ all subsequent terms agree with the ordinary linear tetranacci recurrence. Write $u_j=C_j\cdot u$ for its four nonnegative integer coefficient vectors. In particular $C_{13}$ has four positive entries and $u_{13}\ge1000$. Write $u_{13}=10^k x$ with $1\le x<10$, so $k\ge3$.

Each line $(j,p,q,e)$ of the certificate has $13\le j\le39$, $1000\le p<q\le10000$ and $e\ge-3$. Every four-digit integer in $[p,q)$ contains a zero. Consider the half-open interval of significands
\[
 I=\left[
 p10^e\max_i\frac{C_{13,i}}{C_{j,i}},\quad
 q10^e\min_i\frac{C_{13,i}}{C_{j,i}}
 \right).
\]
If $x\in I$, positivity of the starters gives $p10^{k+e}\le u_j<q10^{k+e}$. As $k+e\ge0$, the first four decimal digits of $u_j$ form an integer in $[p,q)$ and include a zero. The attached 202 intervals cover $[1,10)$, as checked with exact fractions. This contradicts the assumed deletion-free block. The result is an upper bound on the waiting time for any deletion; it does not assert optimality.

Run `python3 verify_prefix36.py` alongside `prefix36.tsv`. The verifier builds the coefficient vectors as rows of powers of the companion matrix, checks every prefix in each line, and verifies coverage in the order given. Its implementation is independent of the interval search.
