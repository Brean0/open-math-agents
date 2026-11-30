# A trillion-step lower bound for zeroless tetranacci periodicity

The full tuple at index **1,000,190,133,959** was previously unseen. For any start index s and positive eventual period P, this proves **s + P > 1,000,190,133,959**. The tuple is (271738128679, 528318724735, 96249955549, 89922946519). The recurrence starts from four ones at index 0. [OEIS A371916](https://oeis.org/A371916)

The search visited each state and retained every four-tuple satisfying the same fixed predicate. Equality compares all four integers. Any earlier occurrence of this tuple would therefore appear in the retained archive. Periodic behavior from index s would make every state at index t ≥ s+P equal to the earlier one at t−P.

At checkpoint 1,000,190,509,056, the archived prefix contained 827,631 distinct tuples. An independent implementation using a different decimal digit traversal replayed the interval from 999,653,638,144 to 1,000,190,509,056, checking both the new tuple and the endpoint. The recorded SHA-256 digest lets anyone check the complete prefix after computing it locally.

To reproduce, use search.cpp and replay.cpp from the [preceding certificate](../100b/README.md). Compile both programs as described there. Run the trajectory through index 1000190509056, then run verify_bound.py on its sample-states.bin and the replay executable. The full-state archive stays local. This computation gives a lower bound on the start plus period; eventual periodicity itself remains open.
