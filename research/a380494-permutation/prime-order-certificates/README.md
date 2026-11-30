# Certified restrictions on the order of primes in A380494

The primes 97, 109, 113 and 127 each occur before **every** larger prime in A380494. These conclusions hold independently of any computed sequence prefix. For the intervening primes, 101 can only be preceded by 103 or 109 among larger primes, and 103 and 107 can only be preceded by 109 among larger primes. Those four possible inversions remain undecided by this certificate.

Combining the result for 97 with the separate exact trajectory through the arrival of 89 shows that the first 25 prime terms of A380494 are precisely the primes from 2 through 97, in order.

## Why the finite certificate works

Write $S(x)$ for decimal digit sum. After a term $x$, the sequence takes the least unused positive multiple of the **driver** $S(x)+1$. A prime $p$ appears immediately after the first term with digit sum $p-1$, because no other driver can select it. The permutation theorem ensures this first term exists.

Fix $p$. Stop just before its first term of digit sum $p-1$. The certificate lists a finite set $A$ of drivers, including the starting driver 2, and proves that every term $x$ through this prefix satisfies $S(x)+1\in A$. Therefore any larger prime appearing before $p$ must belong to $A$. The certificate tests the following conditions for every $d\in A$.

1. The row gives a positive cutoff $L$. If a term $y\ge L$ were selected by $d$ in the prefix, **every** positive multiple of $d$ at most $L$ would have occurred by that selection. This follows immediately from the least-unused rule.
2. A row with $e=0$ provides a positive $d$-multiple $V\le L$ with $S(V)=p-1$. Condition 1 would already have forced $V$ to appear, a contradiction.
3. A row with $e>0$ provides a positive $e$-multiple $V$ with $S(V)=p-1$. Among the positive $d$-multiples at most $L$, there are at least $V/e+1$ with digit sum $e-1$. If the selection in condition 1 occurred, the successors of all but possibly the last of these terms would already have occurred. They are distinct positive $e$-multiples. Hence one is at least $V$, so by the least-unused rule $V$ would have appeared as well. This again gives a contradiction.
4. Consequently any term selected by $d$ in the prefix satisfies $y<L$. For **every** positive $d$-multiple $y<L$ the checker verifies that either $S(y)=p-1$ or $S(y)+1\in A$. Induction from $a_1=1$ now proves the claimed closure of $A$.

This argument uses only the numbers in the certificate. The cutoffs are discovery aids: the checker does not need minimality of $L$ or $V$, any prespecified maximum driver, or an assumption about which terms the sequence has already used.

## Reproducing the verification

Run the following commands in the directory containing the two files.

```sh
c++ -std=c++17 -O2 -Wall -Wextra -Werror audit.cpp -o audit
./audit bounds.tsv
```

The five whitespace-separated columns in `bounds.tsv` are $p,d,L,e,V$. The independent verifier uses a forward decimal digit computation to count integers below $L$ by residue modulo $d$ and digit sum. Appending digit $v$ sends the state $(r,s)$ to $((10r+v)\bmod d,s+v)$. Leading zeros permit a common digit length, and the all-zero string is removed. The verifier handles the equality case at $L$ separately for condition 3, tests the digit counts against direct enumeration at small bounds, verifies both witness arithmetic and closure, and prints every surviving larger prime. All counts fit into 64 bits; the verifier enforces a maximum of 17 decimal digits, and intermediate counts are at most $10^{17}$.

The certificate finder used a separate backward suffix recurrence and dichotomic search for cutoffs. Only `bounds.tsv` and `audit.cpp` are needed for verification.
