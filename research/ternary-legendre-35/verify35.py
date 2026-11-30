"""Exact verification of a ternary Legendre pair of length 35."""
from collections import Counter

WORDS = ("00102200101111021200202221120121221",
         "00012100110201022111202220220112121")
for w in WORDS:
    assert len(w) == 35 and Counter(w) == {"0":11, "1":12, "2":12}
for s in range(1, 35):
    counts = Counter((int(w[(i+s) % 35])-int(w[i])) % 3
                     for w in WORDS for i in range(35))
    assert [counts[j] for j in range(3)] == [22,24,24], (s, counts)
print("Verified both words, their compositions, and all 34 nonzero shifts.")
