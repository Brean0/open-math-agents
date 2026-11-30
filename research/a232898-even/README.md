# The remaining even moduli in Sun’s central binomial residue conjecture

Let $B(k)=\binom{2k}{k}$. Zhi-Wei Sun conjectured that $B(k)+k$ covers every residue modulo $n$ by the time $2k\le n^2+6$. The project’s merged reduction proves several even families. We prove its remaining even case, H2. Together these give the stated bound for every positive even modulus. The odd-modulus case is separate. [OEIS A232898](https://oeis.org/A232898/internal) · [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/92352)

## Choosing the congruences

Write $n=2^e m$, where $e\ge1$ and $m$ is odd, and fix $0\le r<n$. First suppose that $m$ has a prime power $q^a\Vert m$ with $q\ge5$ or $a\ge2$. We construct $0<k<n^2/2$ such that $k\equiv r\pmod n$ and $n\mid B(k)$.

Let $h=2^e$, $M_2=2^{2e-1}$ and $b=h(2^{e-1}-1)$. Impose $k\equiv b+(r\bmod h)\pmod{M_2}$. This specifies the bottom $e$ bits of $k$ and sets bits $e$ through $2e-2$ to one. For every representative satisfying this constraint, the number of one bits is at least $e$ unless $k=b$. Indeed, either a lower bit or a bit at position $2e-1$ or above supplies the additional one. This includes $e=1$, when the middle interval of bits is empty. The exponent of $2$ in $B(k)$ equals the number of one bits of $k$, by the binary digit-sum form of Legendre’s formula.

For every odd prime power $p^d\Vert m$ set $P=p^d$, $u=r\bmod P$, and impose
$$
 k\equiv u+P(P-1)\pmod{P^2}.
$$
The $d$ digits in positions $d,\ldots,2d-1$ are all $p-1$. Doubling $k$ in base $p$ produces a carry from each of those positions. By Kummer’s theorem $p^d\mid B(k)$.

At the distinguished $q^a$ there is a second admissible constraint. Subtract $q^{2a-1}$ from the preceding residue, changing only its highest prescribed digit from $q-1$ to $q-2$. For $q\ge5$ we have $2(q-2)\ge q$, so this digit still generates a carry. In the remaining case $q=3$ and $a\ge2$, the preceding digit is $q-1$ and supplies an incoming carry. Then $2(q-2)+1\ge q$. All $a$ required carries persist. The two choices are distinct modulo $q^{2a}$ and agree modulo $q^a$.

The moduli of these constraints are pairwise coprime and their product is $2^{2e-1}m^2=n^2/2$. The Chinese remainder theorem therefore gives two distinct representatives in $[0,n^2/2)$, one for each distinguished choice. At most one equals $b$. Choose a representative different from $b$. It has at least $e$ one bits, so it is positive and $2^e\mid B(k)$. All the odd prime powers divide $B(k)$ as well, and the low digits at every prime give $k\equiv r\pmod n$. Hence $(B(k)+k)\bmod n=r$.

## Small moduli

An odd positive integer with no distinguished factor as above is $1$ or $3$. The merged reduction treats $m=1$ and $m=3$ with $e\ge6$. In the five remaining cases direct exact evaluation gives the following least indices at which all residues have appeared.

| $n$ | 6 | 12 | 24 | 48 | 96 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Last first occurrence | 12 | 25 | 132 | 181 | 496 |

In every column twice the displayed index is at most $n^2+6$. This proves H2. [Exact verifier](verify.py) · [Verifier output](verifier-output.txt)

The verifier also checks the general construction for every admissible even modulus up to 512. It obtains 64,008 residue witnesses for 240 moduli, including five instances where the first choice hits the exceptional representative. It checks prime valuations independently using Legendre’s floor sums.
