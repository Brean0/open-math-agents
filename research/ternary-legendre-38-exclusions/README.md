# No ternary Legendre pair of length 38 built from affine copies of one word

At length 38, a ternary word with constant off-peak Hamming agreement 12 would give a Legendre pair by adjoining its complex conjugate. The finite exhaustive calculation in `exact38.cpp` excludes such a word. This leaves the existence of a general ternary Legendre pair at length 38 open.

## Why the row search is exhaustive

Write the word in CRT coordinates $(p,j)\in \mathbb Z/2\times\mathbb Z/19$ as rows $U,V$. If its symbol counts are $n_0,n_1,n_2$, summing Hamming agreement over all 38 shifts gives $\sum_i n_i^2=38+37\cdot12=482$. Among triples of nonnegative integers summing to 38, this minimum is attained precisely at permutations of $(12,13,13)$. Relabel to that order. Let $u_i,v_i$ be the row counts of symbol $i$. A word with agreement 12 at every nonzero shift has

$$
\sum_i \bigl(u_i(u_i-1)+v_i(v_i-1)\bigr)=18\cdot12.
$$

The left side counts agreements at nonzero shifts that preserve both rows. With $u_0+u_1+u_2=19$ and $v=(12,13,13)-u$, direct substitution gives exactly the possibilities $(4,7,8),(4,8,7),(8,5,6),(8,6,5)$ for $u$. Interchanging the rows or symbols 1 and 2 reduces these to $u=(4,7,8)$ and $v=(8,6,5)$. [Kotsireas, Liu and Winterhof, *k*-ary Legendre pairs](https://arxiv.org/html/2611.31067v1)

Enumerate each row up to rotation in the 19-cycle. The search fixes the least circular rotation of the mask of the least frequent symbol. Since 19 is prime and the mask is nonempty and proper, all its 19 rotations are distinct. The other two symbols are then assigned in every way with the prescribed counts. This gives 1,312,740 possible $U$ and 1,837,836 possible $V$.

For each $d=1,\ldots,9$, the within-row Hamming agreements of $U$ and $V$ must sum to 12. The opposite shifts give the same agreements. Sorting on this 9-entry signature and matching exact complements leaves 605,772 row-necklace pairs.

For a matched pair put $C(t)=\#\{j:U(j)=V(j+t)\}$. Choosing a relative cyclic shift $c$ of the rows yields cross-row agreement $C(c+d)+C(c-d)$ at shift $(1,d)$. Thus $C(c)=6$ and all nine sums for $1\le d\le9$ must be 12. The search checks all 19 relative shifts for each matched pair, 11,509,668 tests in total. None passes. Reproduce with `c++ -std=c++20 -O3 exact38.cpp -o exact38` and `./exact38`.

This also excludes a partner obtained from a single word by unit decimation, shifts, and optional conjugation and multiplication by a constant cube root of unity. Such transformations preserve agreement up to relabelling shifts by a unit $h$. At a nonzero shift, the real part of a single word's autocorrelation is $E-(38-E)/2$, where $E$ is its Hamming agreement. A Legendre pair has combined autocorrelation $-2$, so its agreements would satisfy $E(s)+E(hs)=24$. But $E(-s)=E(s)$ and $(\mathbb Z/38)^\times/\{\pm1\}$ has order 9. Iterating along the resulting odd cycles forces $E(s)=12$.
