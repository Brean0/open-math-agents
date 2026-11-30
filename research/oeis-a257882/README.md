# Every negative difference occurs in Kimberling’s Rule 1

Consider Clark Kimberling's backward-first rule as used to generate [OEIS A257882](https://oeis.org/A257882). It chooses the greatest unused negative difference leading to a positive unvisited position whenever one exists. Otherwise it chooses the least unused positive difference leading to an unvisited position. Here “positive” includes the position 1, as in the published first move from 2 to 1 and in the project's Lean statement.

**Theorem.** For any nonnegative starting position and any integer starting difference, every negative integer occurs among the differences.

Write $x_n$ for the positions and $d_n$ for the differences, with $n=0$ at the initial state. Every new position and difference is unused. The positive candidates exclude only finitely many integers at any finite stage, so the rule continues indefinitely. The positions form a sequence of distinct nonnegative integers and therefore tend to infinity. There must be infinitely many forward moves, because a tail consisting entirely of backward moves would strictly decrease forever in the nonnegative integers.

Suppose $-k$ is missing, where $k\ge1$. Eventually the position exceeds $k$, and no further move can use any member of the finite set $\{-k,\dots,-1\}$ that ever occurs. At such a position $x_n$, the position $x_n-k$ must already have been visited. Otherwise $-k$ would be an available backward difference, forcing the algorithm to choose one of those finitely many differences. Since $k>0$, the visit to $x_n-k$ is strictly earlier than the visit to $x_n$.

Choose a bound $M$ on the positions of the exceptional initial segment. Whenever a visited value $y>M$ occurs, the value $y-k$ must therefore have occurred earlier. In particular, when the current value is $x_n>M$, none of $x_n+k,x_n+2k,\dots$ can have been visited already. An earlier occurrence of $x_n+jk$ would, by applying the predecessor rule $j$ times, imply a still earlier occurrence of $x_n$.

Now suppose the move from such an $x_n$ goes to $x_n+jk$ with $j\ge2$. The predecessor rule at this new value requires $x_n+(j-1)k$ to have been visited by time $n$, contrary to the preceding paragraph. Thus, after the last visit to a position at most $M$, the only possible positive increment divisible by $k$ is $k$ itself. Choose a positive multiple $H>k$ that also exceeds the absolute values of the finitely many differences in the initial segment through that last visit and the move leaving it. Then $H$ never occurs as a difference.

At every sufficiently late forward move, $H$ is an available positive increment: it is unused and $x_n+H$ is an unvisited larger value in the same residue class modulo $k$. Each such forward move must use a difference at most $H$. Infinitely many distinct positive forward differences cannot lie in this finite interval. This contradiction proves the theorem.

For the permutation conjecture, the questions still to resolve are whether all target positions are visited and whether all positive differences occur for the prescribed initial differences.
