# A search for 30 consecutive primes with gaps at most 10

OEIS A402276 asks whether another run of 30 consecutive primes with every gap at most 10 begins after 113. The finite searches below found no such run starting at a prime $113<p\le 10^{15}$. Existence beyond that cutoff remains open. [OEIS A402276](https://oeis.org/A402276)

The latest run examined prime values from 99,999,999,999,700 through 1,000,000,000,000,299 inclusive. This overlaps the earlier run past $10^{14}$ and leaves 299 integers above $10^{15}$. A qualifying run has span at most $29\cdot10=290$. Thus a run starting at or below the cutoff has room to finish.

Every prime in the latest interval is coprime to $W=19\#=9,699,690$. Split the cyclic list of reduced residues modulo $W$ at gaps exceeding 10. Exactly 6,412 components can hold 30 or more prime values. The scanner visits every relevant lift of every such component, sieves with primes through 499, and discards a lift if no surviving segment can have 30 positions joined by gaps at most 10. It tests the candidate positions for primality by trial division through their square roots.

The final log records all 6,412 windows and 594,946,859,531 placements. It records 64,309 candidate placements after the preliminary tests and no run of 30. The intermediate records report only candidate windows. A separate check reproduces the window and placement counts, checks the log checkpoints, and compares independent primality algorithms at the endpoints, the join, and a candidate chain. See the [scan log](through-quadrillion.log), [audit program](verification/check.py) and [audit output](verification/output.txt).

Reproduce the latest run with a C++20 compiler supporting unsigned 128-bit integers. The last three arguments select the first window, all remaining windows, and the target chain length.

```sh
c++ -std=c++20 -O3 fast.cpp -o fast
./fast 99999999999700 1000000000000300 0 0 30
python3 verification/check.py
```

The earlier checks used a direct sieve through 100,000 and overlapping half-open wheel scans over $[500,1{,}000{,}000{,}500)$, $[999{,}999{,}600,10^{13}+300)$, and $[10^{13}-300,10^{14}+300)$. The [earlier logs](earlier/) record the wheel scans. The [Lean results](Results.lean) prove structural constraints on an admissible chain and show that a verified qualifying prime pattern would imply the requested consecutive-prime statement. The finite range reported here is a computational result.
