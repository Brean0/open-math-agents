# The next fixed point of OEIS A354087

**The first fixed point after 100,000 is 176,376.** The preceding term is $a(176375)=216327$. The largest term in this prefix is 14,185,112.

The complete list of fixed indices through 176,376 is 1, 30, 38, 350, 1603, 1936, 10176, 11976, 46123, 58471, 89870, 176376. Scott R. Shannon’s OEIS comment reports fixed points through 100,000 and suggests that more exist. It also lists 3, although the entry begins $1,3,6$ and therefore $a(3)=6$. The computation confirms the other eleven previously listed indices. [OEIS A354087](https://oeis.org/A354087)

## Independent verification

We use the published initial terms $a(1)=1$ and $a(2)=3$. For each later term, take the smallest unused positive integer $x$ such that $\gcd(x,p)>1$ and the binary representations of $p$ and $x$ share exactly one set bit, where $p$ is the preceding term. This initialization also appears in the project’s formal statement. [Formalization](https://github.com/lefttosolve2/open-math-agents/pull/83724)

- The generator factors $p$. In increasing order within the multiples of each distinct prime factor, it finds the first unused candidate with exactly one shared bit. It takes the least of the resulting candidates. These searches cover every possible candidate because each must share a prime factor with $p$.
- The verifier checks each proposed term independently. For every set bit $b$ of $p$, it enumerates all smaller candidates $b+y$ for which $y$ and $p$ have disjoint binary supports. These partition the integers with exactly one shared bit. Starting with $y=0$, the formula `((y | p) + 1) & ~p` enumerates the permitted values of $y$ in increasing order. The verifier checks freshness and coprimality directly, rejects a proposed term if any smaller candidate qualifies, and verifies the complete fixed-index list.
- A third check tests all positive integers in ordinary ascending order at each of the first 1,000 positions. All 76 terms printed in the OEIS entry agree with the computed prefix.

## Reproduction

```sh
c++ -std=c++20 -O3 search.cpp -o search
c++ -std=c++20 -O3 verify.cpp -o verify
./search 176376 prefix.txt
./verify prefix.txt
```

The last five terms are 178392, 214311, 176856, 216327, 176376. The SHA-256 of the ASCII transcript with one term per line and a final newline is `0aaedb603850b61ddde6cfb0ecd4bec71fcef75c4f23aa3c94f6de4395742d6a`.
