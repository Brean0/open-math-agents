# Correctness of Kurkov’s vector algorithm for A329369

Mikhail Kurkov’s PARI/GP algorithm `a1(n)` in MathOverflow 474166 computes A329369 for every nonnegative integer. We use the program’s `Vecrev(v1)` step, which the prose description omits. [Original question and code](https://mathoverflow.net/questions/474166/another-unique-algorithm-for-the-a329369)

Let $a(0)=1$, and suppose that for all $p,H\geq 0$,

$$
a(2^p(2H+1))=\sum_{q=0}^{p}\binom{p+1}{q}a(2^qH).
\tag{1}
$$

This is the standard excedance-set recurrence for A329369. [Ehrenborg and Steingrímsson, Proposition 2.5](https://www.ms.uky.edu/~jrge/papers/Excedance.pdf) · [OEIS A329369](https://oeis.org/A329369)

**The vector calculation.** Fix a pass of the outer loop with $A\ge1$. Write $u_1,\ldots,u_{A+1}$ for the incoming vector `v3`. Write $w^{(j)}$ for `v2` after its row with index $j$, for $2\le j\le A+1$. For $2\le k\le j$ put

$$
F(j,k)=w^{(j)}_1+k w^{(j)}_2+\sum_{s=3}^{k}w^{(j)}_s,
\qquad F(j,1)=u_j.
$$

The program sets $w^{(j)}_1=u_{j-1}$, $w^{(j)}_2=u_j$, and $w^{(j)}_k=F(j-1,k-1)$ when $3\le k\le j$. The last of these reads the copy of the preceding row in `v5`, first used when $j=3$. Consequently $F(j,2)=u_{j-1}+2u_j$, and, whenever $2\le k<j$,

$$
F(j,k+1)=F(j,k)+u_j+F(j-1,k).
$$

The same identity holds at $k=1$ by the displayed base values. Pascal’s identity now gives, by induction on $k$, for every $j\ge k\ge1$,

$$
F(j,k)=\sum_{h=0}^{k-1}\binom{k}{h+1}u_{j-h}.
\tag{2}
$$

Indeed, in passing from $k$ to $k+1$ the coefficient of $u_j$ becomes $k+1$. The coefficient of $u_{j-h}$ for $1\le h\le k$ becomes $\binom{k}{h+1}+\binom{k}{h}=\binom{k+1}{h+1}$, with out-of-range binomial coefficients equal to zero.

The resulting `v4`, denoted $v$, has $v_1=u_1$ and $v_j=F(j,j)$ for $2\le j\le A+1$. By setting $j=p+1$ and $q=p-h$ in (2), we obtain

$$
v_{p+1}=\sum_{q=0}^{p}\binom{p+1}{q}u_{q+1},\qquad 0\le p\le A.
\tag{3}
$$

This includes $p=0$. If $u_{q+1}=a(2^qH)$, equations (1) and (3) give $v_{p+1}=a(2^p(2H+1))$ throughout the vector. On the last pass the program returns `vecsum(v2) + A*v2[2]`. Its final row has length $A+1$, so this is $F(A+1,A+1)=v_{A+1}$, also when $A=1$.

**The binary indices.** Write $n+1=2^t u$ with $u$ odd, and $N=u-1$. Equation (1) at $p=0$ gives $a(2H+1)=a(H)$. Since $n=2^tN+2^t-1$, applying this rule $t$ times gives $a(n)=a(N)$. When $N=0$ the program immediately returns $1=a(n)$, covering $n=0$ and all inputs of the form $2^t-1$.

Otherwise $N$ is positive and even. Set $X_0=N$. At each nonzero extraction step, write uniquely

$$
X_i=2^{d_i}(2Q_i+1),\qquad X_{i+1}=2^{d_i}Q_i.
$$

The while loop records $d_i$ and replaces $X_i$ by $X_{i+1}$. Since $X_{i+1}<X_i$, it first reaches zero at some $X_r$ with $r\le N$, so the formalization’s fuel also suffices. We have $Q_{r-1}=0$. Each nonzero $X_{i+1}$ is divisible by $2^{d_i}$, so $1\le d_0\le\cdots\le d_{r-1}$. The program processes these exponents in reverse order.

At pass $i$ in the order $r-1,\ldots,0$, the incoming vector has entries $u_{q+1}=a(2^qQ_i)$ for $0\le q\le d_i$. This holds initially because $Q_{r-1}=0$ and the initial vector is all ones. The calculation above produces $v_{p+1}=a(2^p(2Q_i+1))$. For $i>0$, the two descriptions of $X_i$ yield

$$
Q_{i-1}=2^{d_i-d_{i-1}}(2Q_i+1).
$$

The suffix of $v$ starting at one-based index $1+d_i-d_{i-1}$ therefore gives exactly $a(2^qQ_{i-1})$ for $0\le q\le d_{i-1}$. This is the `v3` update in the program, with all its subscripts in range, and proves the invariant down to $i=0$. The returned last entry is $a(2^{d_0}(2Q_0+1))=a(N)=a(n)$.

**Relation to prior work.** Peter Taylor proved the outer bit-by-bit matrix recurrence in May 2024 for an earlier program that takes its triangular matrix as input. Equation (2) identifies what Kurkov’s June 2024 five-vector program computes inside a row. It justifies applying Taylor’s interpretation to these specific loops. [Taylor’s answer](https://mathoverflow.net/a/470752) · [June 2024 algorithm](https://mathoverflow.net/questions/474166/another-unique-algorithm-for-the-a329369)

Contributed by @Brean0 with Codex.
