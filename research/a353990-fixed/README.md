# The next fixed point of OEIS A353990

**The first fixed point after 100,000 is 106,774.** The preceding term is $a(106773)=138473$, and the largest term through this index is 331,776. The last five terms of the checked prefix are 90,908, 138,465, 90,902, 138,473 and 106,774.

Scott R. Shannon’s entry gives the fixed points in the first 100,000 terms and suggests there are more. The complete list through 106,774 is 1, 3, 5, 12, 21, 26, 44, 49, 227, 3488, 5890, 9067, 9310, 37625, 74702 and 106774. [OEIS A353990](https://oeis.org/A353990)

## Verification

Starting from $a(1)=1$, each term is the least unused positive integer $x$ such that $x$ is coprime to the previous term $p$, $x\ne p+1$, and $x$ and $p$ have disjoint binary supports. Two implementations generated all 106,774 terms and compared every value for equality.

- `search.cpp` stores the unused integers in a binary tree, in blocks of 64. A node records the union of the unused low-six-bit patterns among its descendants. The traversal visits smaller integers first. It skips a subtree when its fixed high bits conflict with $p$, or when none of its available low-bit patterns is disjoint from $p$. At a leaf it checks the remaining two conditions. All terms found were within the searched range, so a larger integer outside it could never have been the least candidate.
- `verify.cpp` independently enumerates all nonnegative integers with binary support disjoint from $p$ in increasing order. From such an integer $v$, its successor is `((v | p) + 1) & ~p`. Setting the forbidden bits to one lets the carry skip them. Clearing them after incrementing leaves the least allowed successor. The verifier checks use, coprimality and the exclusion of $p+1$ afresh at every step. It also checks the first 1,000 terms by testing every positive integer in ordinary ascending order.

Both implementations reproduce the fifteen fixed points listed by OEIS. The first 74 values also agree with all values printed in the entry.

## Reproduction

With a C++20 compiler, run these commands in this directory.

```sh
c++ -O3 -std=c++20 search.cpp -o search
c++ -O3 -std=c++20 verify.cpp -o verify
./search 106774 prefix.txt
./verify prefix.txt
```

The regenerated ASCII transcript contains one base-ten term per line, including a final newline. Its SHA-256 is `c664e28f4accacff1448edcd406c8067da9f779d7981b27c2d608b1f58740f2a`. The verifier reports success after matching every term and the complete fixed-point list.
