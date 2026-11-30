# A ternary Legendre pair of length 41

Let $\omega$ be a primitive cube root of unity. Read the following strings as exponent words $a,b$ with indices starting at zero. Set $A_i=\omega^{a_i}$ and $B_i=\omega^{b_i}$.

```text
00101202201210022121111212200121022021010
00001221102221012102112012101222011221000
```

Each word has symbol counts $(13,14,14)$. For every nonzero $s$ modulo 41, collect the 82 ordered differences $a_i-a_{i+s}$ and $b_i-b_{i+s}$ modulo 3. The counts of 0, 1, and 2 are respectively 26, 28, and 28 for every shift. Therefore the sum of the periodic autocorrelations is $26+28\omega+28\omega^2=-2$.

The same first word gives a second construction by taking $B'_i=A_{3i\bmod 41}$. The script checks both pairs by direct counts. Save the two strings as two lines in `witness41.txt` next to `verify41.py` and run `python3 verify41.py`.

The search assigns exponents in orbits of the map $i\mapsto 9i\pmod{41}$, with the rule $a_{9i}=-a_i\pmod 3$. Since $9^2\equiv-1\pmod{41}$, each such word is palindromic and its periodic autocorrelations are real. The symbol counts allow 15,360 assignments. Matching complementary autocorrelations produced the exhibited pair.

The source treats all admissible lengths through 32 and the infinite family $3^r-1$. This certificate gives one additional finite case of its Conjecture 10. [Kotsireas, Liu and Winterhof, *k*-ary Legendre pairs](https://arxiv.org/html/2611.31067v1)
