# Recovering two marked vertices of the quarter-plane from closed walks

Consider GSofer's detector at the corner of the quarter-plane, with coordinates translated to start at zero. Suppose the coloring is zero except for at most two vertices, and that those vertices lie on a common antidiagonal. The distance of that antidiagonal from the corner is unknown. The detector determines the coloring up to a single reflection across the main diagonal.

Timothy Chow suggested the single-antidiagonal case in the [MathOverflow discussion](https://mathoverflow.net/questions/462058). Domotor Pálvölgyi observed there that the shortest closed walks count a vertex on layer $k$ with weight $\binom{k}{a}^2$. A second walk length distinguishes pairs of these weights. Once the two reflection orbits are known, one mixed visit count fixes their relative orientation.

### Two observations determine the reflection orbits

Let $H_m$ be the multiset of reported sums for all rooted closed walks of length $m$, and write $T_m=\sum_{s\in H_m}s$, counting multiplicities. If there is a mark, the least $m$ with $T_m>0$ is $2k$, twice its distance from the corner. The zero labeling gives $T_m=0$ at every length. To recover a ball of radius $R$, finding no positive reading through length $2R$ already certifies that this ball is empty.

For a mark at $(a,b)$ with $a+b=k$, fold across the diagonal so that $a\le b$. There are $B=\binom{k}{a}$ shortest walks from the corner to the mark. A length-$k+2$ walk to it has one left step or one down step. In the former case there are $\binom{k+2}{a+2}$ choices for the horizontal time slots, and $a+1$ legal horizontal words since the single left step cannot come first among the horizontal steps. Exchanging coordinates gives the other case. Hence the number of such walks is
\[
 B(k+1)(k+2)\left(\frac1{a+2}+\frac1{b+2}\right)
 = B\frac{(k+1)(k+2)(k+4)}{(a+2)(b+2)}.
\]
Split each closed walk at a distinguished visit to the mark and reverse the return path. At length $2k$ both pieces have length $k$. At length $2k+2$ their lengths are $k$ and $k+2$, in either order. It follows that the pair of observed values
\[
 \left(T_{2k},\;\frac{T_{2k+2}}{2(k+1)(k+2)(k+4)}\right)
\]
is the sum, over marks, of the planar points
\[
 (w_a,y_a)=\left(\binom{k}{a}^{\!2},\;
 \frac{\binom{k}{a}^2}{(a+2)(k-a+2)}\right),
 \quad 0\le a\le\lfloor k/2\rfloor .
\]
A missing second mark contributes $(0,0)$.

Join the listed points in increasing order of first coordinate, beginning at the origin. The successive segment slopes strictly decrease. For the segment from $a-1$ to $a$, put $u=k+1$ and $t=a(u-a)$. Substitution of $w_a/w_{a-1}=((u-a)/a)^2$ gives the slope
\[
 \frac{(u+1)t+u(u+2)}{u(t+u+1)(t+2u+4)}.
\]
Here $t$ strictly increases with $a$. The numerator of the derivative in $t$, after removing positive factors, is
\[
 -(u+1)t^2-2u(u+2)t-(u+2)^2(u-1),
\]
strictly negative whenever these segments occur. The initial slope from $(0,0)$ to $(w_0,y_0)$ exceeds the next slope because $y_a/w_a$ decreases from $a=0$ to $a=1$. Layers $k=0,1$ have only one folded coordinate.

The sum of two listed points determines their unordered pair, allowing repetitions. Indeed, for equal sums of first coordinates, two different unordered pairs would have first coordinates $x_1<x_2\le x_3<x_4$ with $x_2-x_1=x_4-x_3$. The secant slope on the first interval exceeds that on the last. The inner and outer pairs therefore have different sums of second coordinates. If the list has only two entries, the result follows directly from their distinct first coordinates. This recovers the number of marks and the folded coordinate of each.

### The second factorial moment determines their relative orientation

For a rooted closed walk let $N_p$ count visits to $p$, including both endpoints. With two distinct marks $p,q$, compute from $H_m$ the sum of $s(s-1)$ over all walks. Subtract the two corresponding sums for the one-mark colorings at $p$ and $q$. Those are computable from the two recovered reflection orbits. The difference is $2\sum_{\text{walks}}N_pN_q$. It first becomes positive at length $2k+d(p,q)$, since a shortest such walk goes from the corner to one mark, then to the other, then back to the corner. Thus the distance between the marks is known.

For two distinct folded coordinates $a<c<k/2$, the possibilities have distances $2(c-a)$ and $2(k-a-c)$, which differ. A mark on the main diagonal leaves only one relative orientation, and two distinct marks in the same reflection orbit must be its two members. These cases exhaust the possibilities. All measurements in a nonempty case can be taken through length $\max(2k+2,4k)$.

The detector question for general quarter-plane colorings remains open.
