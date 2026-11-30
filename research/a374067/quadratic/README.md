# Quadratic coefficients of the prime Toeplitz permanent

Stefano Spezia conjectured that putting the first primes in increasing order of distance from the diagonal minimizes a symmetric Toeplitz permanent. In project note #610259, @thehalvo proposed expanding each successive band value in its gaps. They checked coefficientwise comparisons for small orders and proved the linear comparison. Here every quadratic coefficient can be compared at every order. [OEIS A374067](https://oeis.org/A374067) · [Project history](https://lefttosolve.com/p/oeis-a374067)

Let the matrix have order $n\ge2$, diagonal entries 1, and off-diagonal band values of ranks $1,\ldots,n-1$. Write the value of rank $r$ as $1+x_1+\cdots+x_r$. Let $P_\pi$ be the permanent when distance $d$ receives rank $\pi(d)$, and let $P_0$ use rank $d$ at distance $d$. For every permutation of the bands and every $1\le a\le b\le n-1$,

$$[x_a x_b](P_\pi-P_0)\ \ge\ 0.$$

This includes the repeated-variable coefficients. The constant coefficients agree, and the same comparison holds in degree one. Consequently any failure of coefficientwise dominance must occur in degree at least three. The full numerical conjecture remains open.

## Counting two marked entries

For a threshold $c$, put $S_c=\{d:\pi(d)\ge c\}$. Regard the eligible matrix entries as directed edges $(i,j)$ on the vertices $0,\dots,n-1$, where $|i-j|\in S_c$. Both directions occur and there are no loops. Let $d_S(i)$ be the number of such entries in row $i$ for a set $S$ of distances. Symmetry gives the same column degree.

For $a\le b$ set $S=S_b\subseteq T=S_a$. Write $u_i=d_S(i)$, $v_i=d_T(i)$, $x=\sum_i u_i$, and $y=\sum_i v_i$. The number of ordered choices of an $S$-entry and a $T$-entry that share neither row nor column is

$$M(u,v)=xy-2\sum_i u_i v_i+x.$$

Indeed there are $xy$ choices before exclusions. A shared row accounts for $\sum_i u_i v_i$, and a shared column accounts for the same number. A pair sharing both is a single $S$-entry counted twice, giving the correction $x$.

Each permissible pair extends to $(n-2)!$ permutations. If $a<b$, the coefficient of $x_ax_b$ is $(n-2)!M(u,v)$. If $a=b$, divide this expression by two because either marking order gives the same monomial choice.

## Moving a threshold to the largest distances

For a single distance $d$, the row degree is

$$d_{\{d\}}(i)=\mathbf 1_{d\le i}+\mathbf 1_{d\le n-1-i}.$$

It decreases weakly with $d$ at every row. Thus among sets of a fixed number of distances, the largest distances minimize the degree in every row simultaneously. For the increasing arrangement each threshold is precisely such a terminal set. Write $u^0,v^0$ for its two degree vectors. Then $u^0_i\le u_i$ and $v^0_i\le v_i$ for every $i$.

For any graph occurring here, a vertex is incident to at most the total number of undirected edges. Thus $2v_i\le y$ and $2u^0_i\le x^0$, where $x^0=\sum_i u^0_i$. First change $u^0$ to $u$, keeping $v$ fixed. The increase in the expression for $M$ is

$$\sum_i (u_i-u^0_i)(y+1-2v_i)\ge0.$$

Changing $v^0$ to $v$ with $u^0$ fixed gives

$$\sum_i(v_i-v^0_i)(x^0-2u^0_i)\ge0.$$

Adding the two differences yields $M(u,v)\ge M(u^0,v^0)$. The intermediate pair in this algebraic calculation need not itself arise from nested distance sets. This proves the coefficient comparison. In degree one only the total number of eligible entries occurs, so the row bound directly gives the known linear comparison.

The attached verifier independently counts nonattacking pairs by their actual cell coordinates and compares them to the formula for all arrangements through order six, including equal thresholds.
