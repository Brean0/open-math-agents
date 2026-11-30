"""Verify the length-41 certificate using only integer counts."""
from collections import Counter
from pathlib import Path

a, b = Path(__file__).with_name("witness41.txt").read_text().split()
assert len(a) == len(b) == 41
for word in (a, b):
    assert Counter(word) == {"0": 13, "1": 14, "2": 14}
    assert all((int(word[i]) + int(word[(9*i) % 41])) % 3 == 0 for i in range(41))

def counts(w, shift):
    return Counter((int(x) - int(w[(i+shift) % 41])) % 3 for i, x in enumerate(w))

for s in range(1,41):
    assert counts(a,s) + counts(b,s) == {0:26, 1:28, 2:28}
    assert counts(a,s) + counts(a,3*s) == {0:26, 1:28, 2:28}
print("Verified the explicit pair and its one-word construction at all 40 nonzero shifts.")
