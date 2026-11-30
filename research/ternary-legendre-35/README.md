# A ternary Legendre pair of length 35

Kotsireas, Liu and Winterhof constructed ternary Legendre pairs for all admissible lengths through 32 and listed 35 and 38 as the first open lengths. The following pair settles length 35. [Source paper, Section 4](https://arxiv.org/html/2611.31067v1)

Let $\omega$ be a primitive cube root of unity. In each word below a digit $e$ denotes the entry $\omega^e$. Indices run from 0 to 34.

```text
A  00102200101111021200202221120121221
B  00012100110201022111202220220112121
```

Each word has eleven zeros, twelve ones and twelve twos. For each nonzero shift $s$, count the differences of exponents at indices $i$ and $i+s$ modulo 35 across both words. For every $s=1,\ldots,34$, the counts of residues $0,1,2$ modulo 3 are $(22,24,24)$. The periodic autocorrelations therefore sum to $22+24\omega+24\omega^2=-2$. Reversing the subtraction order gives the same counts. Every entry is a cube root of unity, proving all the required conditions.

Both exponent words are invariant under multiplying the index by 6 modulo 35. A search over fixed-content words with this symmetry found the certificate. The [standalone verifier](verify35.py) checks each of the 34 shifts directly with integer arithmetic. This example settles one length of the paper’s Conjecture 10.
