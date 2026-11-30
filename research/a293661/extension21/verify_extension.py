"""Check completed extension logs and any new terms using the frozen independent Python audit."""
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
audit = runpy.run_path(str(here.parent / "verify.py"))
for n in (20, 21):
    length, all_words, excluded, kept, sieve, mr, trial, cycles = map(int, (here/f"complete-{n}.txt").read_text().split())
    assert length == n and all_words == audit["primitive_roots"](n, lambda k: 4**k)
    q = 3 if n == 21 else 0
    assert kept == audit["primitive_roots"](n, lambda k: audit["surviving_closed_words"](k, n, q))
    assert excluded + kept == all_words and sieve + mr + trial + cycles == kept
    files = list(here.glob(f"cycle-{n}-*.txt"))
    assert len(files) == cycles
    for f in files:
        values = list(map(int, f.read_text().split()))
        digits = format(values[0], "o")
        assert len(digits)==n and min(values)==values[0]
        assert values == [int(digits[i:]+digits[:i], 8) for i in range(n)]
        assert len(set(values))==n and all(audit["is_prime"](v) for v in values)
    print(f"{n} digits: all {all_words:,} primitive necklaces accounted for; {n*cycles} confirmed terms.")
