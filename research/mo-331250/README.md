# The winning probability in the asymmetric coin game

Alice needs $a>0$ more points and Bob needs one. Alice names a positive stake. A fair coin gives that stake to Alice or to Bob. The first player to reach their target wins. After any nonterminal toss, rescale so Bob again needs one point. The question asks for the supremum $p(a)$ over strategies that choose the stake from this normalized ratio alone. [Original question](https://mathoverflow.net/questions/331250)

The following limit gives $p(a)$ for every real $a>0$. Its coefficients are rational numbers computed once for all starting ratios. Each finite sum is a certified lower bound. The formula has no optimization over real-valued stakes or strategies. It gives a convergent representation, with no claimed stopping rule for a prescribed approximation error.

## Rational thresholds

Start with $T_0(0)=\infty$ and $T_0(1)=0$. Given a row $T_n(0),\ldots,T_n(K)$ with $K=2^n$, set $T_{n+1}(j)=\infty$ for $0\le j\le K$. For $K<j\le2K$, put

$$
T_{n+1}(j)=\max_{j-K\le i\le K} C(T_n(i),T_n(j-i)).
$$

For finite nonnegative $h,t$, the combination is

$$
C(h,t)=\min\left(t,\frac{t(1+h)}{1+t}\right).
$$

Set $C(\infty,t)=t$ for finite $t$, $C(h,\infty)=1+h$ for finite $h$, and $C(\infty,\infty)=\infty$. Then

$$
\boxed{p(a)=\lim_{n\to\infty} 2^{-n}\sum_{j=1}^{2^n}\mathbf1\{a<T_n(j)\}.}
$$

The comparison is strict, including when $a$ is itself an entry in the table. For instance, row two is $(\infty,\infty,\infty,1,0)$. A starting ratio of exactly one permits two favorable coin strings out of four, while a starting ratio strictly between zero and one permits three.

## Proof for a fixed number of tosses

First allow the stake to depend on the whole history. Count length-$n$ bit strings on which Alice has already won by toss $n$. A win before the deadline includes every extension of that prefix. For a positive ratio $a$ and each $1\le j\le 2^n$, we claim that some depth-$n$ strategy wins on at least $j$ strings exactly when $a<T_n(j)$.

At depth zero a live game has no wins. In the induction step, a stake at least $\max(a,1)$ wins on every head string, proving the assertion for $j\le K$. For $j>K$, both branches must contribute. If we ask the head branch to provide $i$ strings and the tail branch to provide $j-i$, the feasible range is $j-K\le i\le K$. Write $h=T_n(i)$ and $t=T_n(j-i)$.

Any usable stake $x$ satisfies $0<x<1$, since the tail branch must still be live. On tails the new ratio is $a/(1-x)$, so we require $a<t(1-x)$ for finite $t$. If $t=0$ this is impossible. On heads Alice has either already won ($a\le x$), or she needs the new ratio $a-x$ to be strictly below $h$. Thus, for $0<h<\infty$, the head condition is $a<h+x$. For $h=0$ it is $a\le x$ and for $h=\infty$ it is automatic.

For finite $h,t$ the supremum of the feasible ratios for this split is the supremum over $0<x<1$ of $\min(h+x,t(1-x))$. If $h<t$, the crossing is at $x=(t-h)/(1+t)$ and gives $t(1+h)/(1+t)$. If $h\ge t$, the supremum is $t$, approached at $x=0$. Every positive ratio strictly below the stated cutoff is feasible. The positive cutoff itself is infeasible, since at the crossing the tail inequality is strict, and in the second case $x>0$. This also covers the weak head inequality when $h=0$. With only the head constraint, the open upper limit on $x$ gives the cutoff $1+h$. With only the tail constraint, its cutoff is $t$. With neither, every positive $a$ works. These are just the three infinite arguments in $C$. Maximizing over the finite list of splits proves the induction claim.

At each $a$, the attainable counts are consecutive starting at zero. The sum of indicators therefore gives the maximum win count. Dividing by $2^n$ gives the finite-horizon probability $L_n(a)$ with history-dependent decisions. This sequence is nondecreasing because a winning prefix remains winning at every later deadline.

## Why the same limit holds for stationary strategies

For any stationary strategy, the event of eventually winning is the increasing union of its events of winning by toss $n$. Its eventual win probability is consequently at most $\sup_n L_n(a)$.

For the reverse inequality fix $a,n$ and a finite strategy tree attaining $L_n(a)$. There are finitely many distinct positive ratios at its decision nodes. At each such ratio retain as actions the stakes used at all nodes carrying that ratio, and also the stake $\max(1,a')$ for the current ratio $a'$. Apply each action by the ordinary normalized transition. Introduce absorbing win and loss states and send any otherwise unrecorded live successor to loss. This finite Markov decision process can reproduce every win in the original depth-$n$ tree.

For $0<\lambda<1$ give a win at time $T$ the discounted reward $\lambda^T$, and give zero reward to a loss or never winning. On the finitely many live states, the operator taking the maximum discounted expected next value is a contraction of factor $\lambda$, with boundary values one and zero at win and loss. Select a maximizing action in each state of its unique fixed point. The resulting stationary deterministic policy has that value: its fixed-policy operator has the same fixed point by contraction. Iteration from zero shows that the value dominates every finite strategy tree, so at $a$ it is at least $\lambda^n L_n(a)$.

Extend the stationary policy to every positive ratio by using the all-in stake at unrecorded ratios. Every rewarded finite-process trajectory is still a win in the actual game. Its undiscounted win probability is at least $\lambda^n L_n(a)$. Letting $\lambda$ tend to one gives $p(a)\ge L_n(a)$ for each $n$, which proves the formula.

## Exact evaluation

The companion [Python implementation](value.py) builds rows with rational arithmetic and compares them against direct maximization over intervals of possible stakes. It tests 452 starting ratios and horizons, including finite thresholds and points between them. For $a=3/2$, the first eight bounds are $1/2,1/2,5/8,5/8,21/32,11/16,89/128,45/64$. The predecessor discussion gives analytic upper bounds and exact infinite-horizon values on two special sets. [Earlier work on Mathematics Stack Exchange](https://math.stackexchange.com/questions/2973319/random-game-using-real-numbers)
