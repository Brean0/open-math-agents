# A border formula for a stopped binary word

Toss a fair coin until a fixed nonempty binary word $w$ first appears. Read all tosses, including the terminating word, as a binary integer, with leading zeros allowed. For an odd modulus $h$, the probability of divisibility is a ratio of two integer determinants of orders $h-1$ and $h$. The pattern enters only through its borders. For $w=11$ and $h=3$, the determinants are 10 and 17. [Original question](https://mathoverflow.net/questions/145887)

## Construct the matrix

Let $m=|w|$. A nonempty border is a prefix of $w$ that is also a suffix. Include the full word. Write $B$ for the set of border lengths and $p_b$ for the binary value of the prefix of length $b$. Start with the identity matrix $D=I_h$, indexing rows and columns by residues modulo $h$. For every row $r$ and every $b\in B$, put $t=2^{-b}(r-p_b)\pmod h$ and add the following three entries. All column indices are modulo $h$, and coincident entries are added.

| Column | Increment in row $r$ |
| --- | --- |
| $t$ | $2^b$ |
| $2t$ | $-2^{b-1}$ |
| $2t+1$ | $-2^{b-1}$ |

If $D_{\widehat0,\widehat0}$ is obtained by deleting row and column zero, then the required probability is

$$
\boxed{\Pr(h\mid X)=\frac{\det D_{\widehat0,\widehat0}}{\det D}}.
$$

The determinant of an empty matrix is 1. For $11$ the two borders are $1$ and $11$. At modulus 3 the rule gives

$$
D=\begin{pmatrix}2&0&-1\\-1&4&-2\\0&-3&4\end{pmatrix},
\qquad
\Pr(3\mid X)=\frac{4\cdot4-(-2)(-3)}{17}=\frac{10}{17}.
$$

## Why it works

For a binary word $u$, let $T_u$ be the weighted append matrix. In row $r$, its only nonzero entry has weight $2^{-|u|}$ in the column $2^{|u|}r+\operatorname{val}(u)\pmod h$. Concatenation corresponds to multiplying matrices in reading order. Let $Q=T_0+T_1$. Let $A$ be the sum of $T_u$ over words avoiding $w$, including the empty word. Let $F$ be the sum over words whose first occurrence of $w$ ends at their last letter. These sums converge entrywise. The probability of avoiding $w$ for $jm$ tosses is at most $(1-2^{-m})^j$, by inspecting $j$ disjoint blocks. In particular, $F_{0,r}$ is the probability of final residue $r$.

Appending one letter to an avoiding word yields either a nonempty avoiding word or a first-hit word, each exactly once. Thus

$$
A(I-Q)+F=I.
$$

There is a second decomposition. Append the entire word $w$ to an avoiding word $u$. Its first occurrence ends exactly $b$ letters into the appended word, for some $1\le b\le m$. Those $b$ letters are both the suffix of the first occurrence and the prefix of the final occurrence, so $b\in B$. What follows is precisely $w[b:]$, the suffix left after removing the first $b$ letters. Conversely, given a first-hit word and any $b\in B$, appending $w[b:]$ produces a word ending in $w$. Removing the final $m$ letters leaves a proper prefix of the first-hit word, which avoids $w$. This gives the matrix equation

$$
A T_w=F\sum_{b\in B}T_{w[b:]}.
$$

Because $h$ is odd, $T_w$ is invertible. The product $T_{w[b:]}T_w^{-1}$ has entry $2^b$ in column $2^{-b}(r-p_b)$ of row $r$. This follows either by inverting the affine append map or by cancelling $T_{w[b:]}$ in $T_w=T_{w[:b]}T_{w[b:]}$. Denote the resulting matrix by $R_b$. Substitution in the first identity gives

$$
F\left[I+\sum_{b\in B}R_b(I-Q)\right]=I.
$$

The bracket is exactly $D$ above. This identity holds for every starting residue, so $D$ has a left inverse. Being square, it is invertible and $F=D^{-1}$. The cofactor formula for entry $(0,0)$ proves the claim.

## Even moduli

Write the original modulus as $k=2^v h$ with $h$ odd, and let $p=\operatorname{val}(w)$.

- If $v\le m$, the last $v$ bits are fixed. When $2^v\nmid p$, the probability is zero. When $2^v\mid p$, use the odd-modulus formula for $h$.
- If $v>m$ and $p\ne0$, the final $m$ bits already preclude divisibility by $2^v$, so the probability is zero.
- If $v>m$ and $p=0$, the probability is $2^{-m}$. The first $m$ tosses being zero gives the integer zero. Every longer first-hit word ends in a 1 immediately followed by exactly $m$ zeros, so its integer has exactly $m$ factors of 2.

## Arithmetic cost

The prefix function of Knuth, Morris and Pratt finds all border lengths in $O(m)$ time. One pass also computes the prefix residues and the needed powers of 2 modulo $h$. The rule uses $O(h|B|)$ matrix increments. Factoring a dense $h\times h$ matrix over the rationals gives a total of $O(m+h|B|+h^3)$ arithmetic operations and $O(m+h^2)$ storage. One linear solve for the first row of the inverse suffices. These are arithmetic-operation bounds; the coefficients have bit lengths depending on $m$. This achieves linear time in the pattern length for every fixed modulus. A uniform $O(mk)$ bound for arbitrary $m,k$ does not follow from this determinant evaluation.

The companion `verify.py` evaluates the formula in rational arithmetic and compares it with the full pattern-prefix and residue Markov chain on small inputs.
