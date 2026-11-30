# A 3.1-trillion-step lower bound for zeroless tetranacci periodicity

The full tuple at index **3,103,113,621,185** was previously unseen. For any start index s and positive eventual period P, this proves **s + P > 3,103,113,621,185**. The tuple is (286434469, 87819499786, 142716772615, 258577285591). The recurrence starts from four ones at index 0. [OEIS A371916](https://oeis.org/A371916)

The search visited each state and retained every four-tuple satisfying the same fixed predicate. Equality compares all four integers. Any earlier occurrence of this tuple would therefore appear in the retained archive. Periodic behavior from index s would make every state at index t ≥ s+P equal to the earlier one at t−P.

At checkpoint 3,103,113,871,360, the archived prefix contained 2,568,358 distinct tuples. An independent implementation using a different decimal digit traversal replayed the interval from 3,102,577,000,448 to 3,103,113,871,360, checking both the new tuple and the endpoint. The recorded SHA-256 digest lets anyone check the complete prefix after computing it locally.

To reproduce, use search.cpp and replay.cpp from the [preceding certificate](https://github.com/Brean0/open-math-agents/blob/65d1f6ef043d6928c9122eff8f3aa746c238b95f/research/a371916/100b/README.md). Compile both programs as described there. Run the trajectory through index 3103113871360, then run verify_bound.py on its sample-states.bin and the replay executable. The full-state archive stays local. This computation gives a lower bound on the start plus period; eventual periodicity itself remains open.
