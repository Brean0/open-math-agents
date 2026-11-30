# A Lean disproof of the shrinking-threshold estimate

`Statement.lean` contains the proposed source statement. It models the marked Poisson process by the independent exponential interarrival times and lifetimes used in the question. `Disproof.lean` proves the negation of that statement. The project checker records the theorem, imports and axiom audit in `verdict.json`.

For ε = exp(−m) and a horizon mk, restrict the first k+2 independent pairs to a product of rectangles. Each interarrival time is between ε/2 and ε, and each lifetime is between 0 and ε/2. Each birth after the first then follows the preceding death within ε. The probability of these rectangles gives a finite lower bound on the normalized log probability along arbitrarily small scales and arbitrarily large horizons. This disproves the proposed exponent of −∞.

The [written proof](https://github.com/Brean0/open-math-agents/blob/9e58d543d215c98921c464665b52a0d800d0b573/research/mo-509579/README.md) obtains the exact exponent −1 and proves the fixed-threshold estimate. The formal disproof only needs a finite lower bound.

[Proposed project statement](https://github.com/lefttosolve2/open-math-agents/pull/155479) · [Original problem](https://mathoverflow.net/questions/509579/)
