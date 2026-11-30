# Prime powers in the greedy coprime hexagonal spiral

Every prime power occurs in A397826. More generally, if a term $x$ occurs, then every $m$ with $2\le m\le x$ whose prime factors all divide $x$ occurs by that step. Consequently the full conjecture is equivalent to the appearance, for each $k$, of a term at least $k$ divisible by every prime up to $k$. Whether such terms exist for arbitrarily large $k$ remains open. [Sequence definition](https://oeis.org/A397826)

## Which labels are forced before a given term

Every finite prefix can be extended by a prime greater than all the labels placed so far. Greedy choices therefore exist, all labels are at least 2, and they are distinct. In particular, for every bound $M$, only finitely many terms are at most $M$.

Suppose the current term is $x$ and $2\le m\le x$, with every prime factor of $m$ dividing $x$. The label 2 is already at the origin. Each neighbor coprime to $x$ is coprime to $m$. If $m>2$ was still unused, it was eligible at this step, so the least eligible label $x$ satisfies $x\le m$. This proves the assertion.

For the equivalence, apply the assertion to a term $x\ge m$ divisible by every prime up to $m$. Conversely, if all labels occur, then $(k+2)!$ gives a suitable term for each $k$.

## Why each prime power occurs

Fix a prime $p$ and $e\ge1$, and put $m=p^e$. Suppose $m$ never occurs. The assertion above shows that every placed multiple of $p$ is strictly less than $m$. The finitely many labels less than $m$ occupy only finitely many cells. In particular, all cells carrying a multiple of $p$ lie in a bounded region.

There are arbitrarily late spiral cells with no neighbor in this region. In the axial coordinates of the statement, the starting cell of ring $r+1$ is $(r+1,-r)$: the first move reaches $(1,0)$, and the moves of each completed ring followed by the first step of the next have displacement $(1,-1)$. Choose one of these cells after all terms at most $m$ have been placed, sufficiently far that none of its neighbors carries a multiple of $p$. The missing $m$ is eligible there, so the greedy label must be at most $m$. This contradicts the choice of step.

The same proof works on any sequence of distinct cells in a locally finite graph, with the rule of taking the least unused label coprime to all earlier adjacent labels.
