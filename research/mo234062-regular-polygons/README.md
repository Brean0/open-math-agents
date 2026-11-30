# Rigidity of the regular configurations in Bosunoi's complex moment problem

Let $n\ge 2$, let $d=n-1$, and normalize the test circle to the unit circle. The question asks whether constancy of $\sum_{j=1}^n |z-a_j|^{2d}$ for $|z|=1$ forces the $a_j$ to form a regular polygon centered at zero, allowing the all-zero configuration in the algebraic formulation. Nikolov and Rafailov pose the single-exponent converse in Remark 2. In a related discussion, dxiv proved the converse when the moduli are all equal by reducing to ordinary power sums. [Bosunoi's equations](https://mathoverflow.net/questions/234062/system-of-complex-equations) · [Nikolov and Rafailov](https://arxiv.org/abs/1108.4652) · [Concentric-circle case](https://mathoverflow.net/questions/227009/regular-polygon-question)

We prove three statements for the single exponent $2n-2$.

1. For each $n$ there is $\epsilon_n>0$ such that the conjecture holds whenever $\max_j |a_j|<\epsilon_n$.
2. At every regular polygon of nonzero radius, all sufficiently near solutions are regular. The Jacobian in the directions transverse to rotation and change of radius is invertible.
3. If the moduli are contained in $\{r,r^{-1}\}$ for some $r>0$, the conjecture holds. In particular a solution using two distinct reciprocal radii is impossible.

## The moment equations

Replacing $z$ by $-z$ leaves the constancy condition unchanged. The Fourier equations at the positive frequencies $1\le k\le d$ can be written as
\[
\sum_j a_j^k P_k(|a_j|^2)=0,\qquad
P_k(t)=\sum_{\ell=0}^{d-k}\binom d\ell\binom d{\ell+k}t^\ell .
\]
This follows by multiplying the binomial expansions of $(1+\overline z a_j)^d$ and its conjugate on $|z|=1$. The same formula follows from Bosunoi's stated coefficients by reversing the inner index. In particular $P_k(0)=\binom dk>0$. A regular $n$-gon at any radius satisfies every equation, since the $k$th powers of its directions sum to zero.

## Uniform rigidity near the center

Discard the all-zero case. Relabel a point of maximum modulus as $a_n$ and put $b_j=a_j/a_n$, so $|b_j|\le1$ and $b_n=1$. Let $t=|a_n|^2$. After division by $a_n^k$, the normalized equations are
\[
G_k(t,b)=\sum_{j=1}^n b_j^k P_k(t|b_j|^2)=0,\qquad 1\le k<n.
\]
These are real-polynomial equations in $t$ and the real and imaginary parts of $b_1,\ldots,b_{n-1}$. At $t=0$ the first $n-1$ power sums vanish. Newton's identities give a monic root polynomial of the form $X^n+C$. Its root $b_n=1$ gives $C=-1$. Hence the normalized solutions at zero form a finite set, consisting of the labelings of the $n$th roots of unity with $b_n=1$.

At each such labeling the complex derivative in the first $n-1$ variables is the matrix with entry $kP_k(0)b_j^{k-1}$. It is a Vandermonde matrix with nonzero row factors, and the $b_j$ are distinct. Its real derivative is therefore invertible. The real implicit function theorem makes the solution $b$ unique near that labeling for each sufficiently small $t$. The same fixed labeling solves the equations for all $t$.

If the first assertion failed, there would be nonregular solutions with $t\to0$. Their normalized coordinates are in the closed unit polydisk. A convergent subsequence would limit to one of the labelings just considered and would eventually lie in its uniqueness neighborhood. That contradiction proves the uniform claim.

## Local rigidity at every radius

Write $a_j=(r+s_j)e^{i(\theta+2\pi j/n+t_j)}$ near a regular polygon of radius $r>0$. For each $k$ put $L_k(r)=r^kP_k(r^2)$. Both $L_k(r)$ and $L'_k(r)$ are positive. After canceling a common phase, the linearized equation at frequency $k$ is
\[
L'_k(r) S_k + i k L_k(r) T_k=0,
\quad
S_k=\sum_j e^{2\pi i j k/n}s_j,\quad
T_k=\sum_j e^{2\pi i j k/n}t_j .
\]
The variations $s_j,t_j$ are real. Conjugating the equation at frequency $n-k$ gives a second equation with the opposite sign on the angular term. Its combination with the first forces $S_k=T_k=0$, since
\[
(n-k)L_{n-k}(r)L'_k(r)+kL_k(r)L'_{n-k}(r)>0.
\]
For even $n$ at $k=n/2$, the same conclusion follows directly by taking real and imaginary parts. Thus only constant radial and angular variations remain. Fixing the last point's radial and angular coordinates eliminates both. The restricted derivative is a square real matrix of full rank. By the implicit function theorem, the other points are uniquely determined locally by the last point. The rotated and rescaled regular polygon gives that solution.

As a consequence, the connected component of the all-zero configuration in the full labeled solution set is exactly the family of regular configurations, including zero. This family is closed because it is a finite union of complex lines, one for each labeling. It is relatively open by the two rigidity results just proved. It is path connected because each of its lines goes through zero.

## Two reciprocal radii

Write $a_j=r_j u_j$ with $|u_j|=1$ and $r_j\in\{r,r^{-1}\}$. The identity
\[
 |z-r^{-1}u|^{2d}=r^{-2d}|z-r u|^{2d}\qquad(|z|=|u|=1)
\]
turns the given sum into a weighted sum for the common radius $r$, with weights $w_j=1$ or $r^{-2d}$. Its positive Fourier coefficients give $\sum_j w_j u_j^k=0$ for $1\le k<n$, since the common radial factors are nonzero.

Set $W=\sum_j w_j$ and take the square matrix with entries $V_{kj}=\sqrt{w_j/W}\,u_j^k$ for $0\le k<n$. The vanishing moments and their conjugates show that $VV^*=I$. Therefore $V^*V=I$. Column norms give $nw_j=W$ for every $j$. Distinct columns are orthogonal, so their directions have ratios that are nontrivial $n$th roots of unity, by the geometric-series identity. The directions form a regular $n$-gon. Equal weights force a common radius when $r\ne1$, and for $r=1$ the common radius is given. This also treats repeated directions, since equal directions could not have orthogonal columns.

The unrestricted conjecture still allows configurations at other radii and away from the neighborhoods in these proofs.
