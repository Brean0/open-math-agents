# No new terms of A293661 through 19 octal digits

For every positive integer below $8^{19}$, the non-repdigit circular primes in base 8 are precisely the 48 known terms. Thus $a(49)$, if it exists, exceeds $8^{19}=144115188075855872$. The endpoint itself is a composite power of 8. The published entry gave the bound $8^{12}$. [OEIS A293661](https://oeis.org/A293661)

The 48 terms occur at lengths 2, 4, 6 and 8, with counts 8, 20, 12 and 8. At all other lengths through 19 the count is zero. The two searches below used different enumerations, compositeness tests and rotation directions. Both finished and returned exactly the same set of integers.

## Main search

A multiple-digit circular prime has odd digits throughout. A zero moved to the final position gives a positive multiple of 8. Once zeros are removed, any even digit in the final position gives an even number greater than 2. A repeated block of $e$ digits, repeated $k>1$ times, has value equal to the block value times $1+8^e+\cdots+8^{(k-1)e}$. For a non-repdigit word both factors exceed one. We can therefore inspect one representative of each primitive necklace on $\{1,3,5,7\}$. Each accepted necklace yields exactly as many distinct terms as its length.

`search.cpp` generates the lexicographically least representative by the Fredricksen–Kessler–Maiorana recursion and admits only words of full period. For odd $n$ it first screens all rotations modulo 3. At $n\equiv2\pmod4$ it uses 5. At multiples of four it generates all primitive necklaces. Writing $K=8^n-1$, left rotation past the leading digit $d$ sends $x$ to $8x-Kd$. For the selected prime $q$, we have $K\not\equiv0\pmod q$. Given the digits, there is exactly one possible closed path of rotation residues, because the closing equation modulo $q$ has a unique solution. Generating paths on nonzero residues discards words having a rotation divisible by $q$. At these lengths every multiple-digit odd word exceeds $q$.

For every surviving necklace, the program checks each rotation for a proper prime factor at most 97 and then tests the strong base-2 Fermat condition. A failed condition certifies compositeness. For every orbit surviving both tests it proves each rotation prime by integer trial division through its square root. Fixed-width 64-bit operations handle the digit words. Modular products use unsigned 128-bit arithmetic. There is no probable-prime acceptance.

The total number of primitive necklaces of length $n$ is $\frac1n\sum_{e\mid n}\mu(n/e)4^e$. For the residue screen, form the matrix $M_{r,s}=\#\{d\in\{1,3,5,7\}:8r-Kd\equiv s\pmod q\}$ on nonzero residues. The same formula with $\operatorname{tr}(M^e)$ in place of $4^e$ counts the surviving primitive necklaces. Indeed $8^e-1$ is invertible mod $q$ for every divisor $e$ of $n$, so each repeated digit block has a unique periodic state path and its state period divides its digit period. The program asserts this count and the partition of all survivors on every completed length.

## Independent search

`crosscheck.cpp` works with labelled half-words. From length 4 onward it uses the product $Q$ of the two smallest odd primes for which $8^n-1$ is invertible modulo each prime. For lengths 2 and 3 it uses every labelled odd-digit word. For each start residue coprime to $Q$, it independently lists every possible digit string of each half-length whose successive residues stay coprime to $Q$, recording the start and end residues. Joining a left half going from $u$ to $v$ with a right half going from $v$ to $u$ enumerates all surviving full words. Uniqueness of the closed residue assignment follows as above, now modulo $Q$.

The verifier rotates each such word to the right and compares integers to retain one representative of full period. It tests divisibility by the odd primes below 128, uses the ordinary base-3 Fermat test for further rejections, and positively verifies survivors by trial division. It compares the resulting sets against the main search's term files, separately at all 18 lengths. At length 19 the half-word join enumerated 524,288 labelled words. Exactly 27,594 primitive rotation classes survived that verifier's residue screen, and none was circular prime.

`verify.py` independently checks the theoretical counts by subtracting proper periods, checks all output rotations by Python string rotation and trial division, and compares the results to the OEIS 42-value initial data and its four complete length counts. The main search accounts for 19,661,846,180 primitive necklaces in total.

## Per-length accounting

The residue, divisor and base-2 columns count certified rejections. No length had any remaining composite rejected at the final trial-division stage. The last column counts integers, including all rotations of each prime necklace.

| Digits | Primitive necklaces | Residue screen | Small divisor | Base 2 | Prime necklaces | Terms |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 6 | 2 | 0 | 0 | 4 | 8 |
| 3 | 20 | 15 | 5 | 0 | 0 | 0 |
| 4 | 60 | 0 | 55 | 0 | 5 | 20 |
| 5 | 204 | 180 | 24 | 0 | 0 | 0 |
| 6 | 670 | 483 | 183 | 2 | 2 | 12 |
| 7 | 2,340 | 2,220 | 119 | 1 | 0 | 0 |
| 8 | 8,160 | 0 | 8,110 | 49 | 1 | 8 |
| 9 | 29,120 | 28,480 | 640 | 0 | 0 | 0 |
| 10 | 104,754 | 91,939 | 12,777 | 38 | 0 | 0 |
| 11 | 381,300 | 377,700 | 3,600 | 0 | 0 | 0 |
| 12 | 1,397,740 | 0 | 1,396,310 | 1,430 | 0 | 0 |
| 13 | 5,162,220 | 5,141,340 | 20,880 | 0 | 0 | 0 |
| 14 | 19,172,790 | 18,158,189 | 1,014,544 | 57 | 0 | 0 |
| 15 | 71,582,716 | 71,458,692 | 124,024 | 0 | 0 | 0 |
| 16 | 268,431,360 | 0 | 268,403,279 | 28,081 | 0 | 0 |
| 17 | 1,010,580,540 | 1,009,830,420 | 750,120 | 0 | 0 | 0 |
| 18 | 3,817,733,920 | 3,730,469,438 | 87,263,807 | 675 | 0 | 0 |
| 19 | 14,467,258,260 | 14,462,658,060 | 4,600,200 | 0 | 0 | 0 |

## Reproduction

Build and run from this directory. The main program resumes its own per-length checkpoints and skips lengths for which a completion record already exists. To repeat from scratch, copy the two C++ source files and the Python verifier to an empty directory before running these commands.

```sh
c++ -std=c++20 -O3 search.cpp -o search
./search 2 19 14400
c++ -std=c++20 -O3 crosscheck.cpp -o crosscheck
./crosscheck
python3 verify.py
```

The saved outputs are `search.log`, `crosscheck.log`, `complete-N.txt` and the 12 `cycle-N-M.txt` files. In a completion record the fields are length, theoretical primitive necklaces, rejected by residue screen, surviving residue screen, rejected by a proper small divisor, rejected by Miller–Rabin base 2, rejected by trial division, and accepted necklaces.
