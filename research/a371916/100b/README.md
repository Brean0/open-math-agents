# A lower bound on the first possible cycle of the zeroless tetranacci sequence

The four-term state at index **100,393,766,936** has never appeared at an earlier index. If the sequence becomes periodic from index s with positive period P, then **s + P > 100,393,766,936**. The trajectory starts at index 0 with (1,1,1,1). Each step shifts the tuple and appends the sum of its four entries after removing every zero from its decimal expansion. [OEIS A371916](https://oeis.org/A371916)

The new state is (1116299569, 153514786, 1572612445, 2965596631). The program visits every state in order and retains every tuple satisfying a fixed predicate on its first and last terms. Equality tests compare all four integers. If the reported tuple had occurred earlier, the earlier occurrence would have satisfied exactly the same predicate and would already be in the archive. For any t at least s+P, the tuple at t equals the one at t−P, proving the bound.

The production search retained 82,689 sampled tuples through checkpoint 100,394,860,544. The complete binary archive prefix has SHA-256 digest recorded in record.json. The separate replay program uses three-digit decimal groups to recompute the last 536,870,912 transitions of that checkpoint interval, independently checking both the fresh tuple and the final checkpoint. No cycle witness was found in this calculation.

## Reproduction

In this directory compile the following files with a C++20 compiler supporting unsigned 128-bit integers.

```sh
c++ -O3 -std=c++20 search.cpp -o search
c++ -O3 -std=c++20 replay.cpp -o replay
./search --selftest
mkdir -p trajectory
./search trajectory 100394860544 4102444800
python3 verify_bound.py trajectory/sample-states.bin ./replay
```

The third argument to the search is a Unix wall-clock cutoff. The listed target index terminates the run independently of this cutoff. In addition to checking the archive digest and both independent replay endpoints, the Python verifier checks the stored predicate, strict increase of indices, and uniqueness of all 82,689 four-tuples. The archive can be regenerated locally from the source.
