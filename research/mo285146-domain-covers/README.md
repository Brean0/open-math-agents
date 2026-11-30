# Noetherian domain covers reduce to connected rings

A commutative Noetherian ring is called connected here if its only idempotents are 0 and 1. The following two assertions are equivalent.

1. Every commutative Noetherian ring is a homomorphic image of a finite product of Noetherian domains.
2. Every connected commutative Noetherian ring is a homomorphic image of a single Noetherian domain.

The first assertion is the question posed on [MathOverflow](https://mathoverflow.net/questions/285146). The equivalence leaves the connected case open.

## From connected rings to arbitrary rings

Every Noetherian ring splits as a finite product of connected Noetherian rings. To see that the splitting stops, fix a Noetherian ring R and induct over the kernels of its quotient maps, in decreasing order of inclusion as a well-founded relation. A nontrivial idempotent e in a quotient S splits it as the product of S/(e) and S/(1−e). Both composites from R have kernel strictly larger than the kernel of R → S. Apply induction to both quotients and concatenate their finite families of factors. A connected quotient finishes that branch of the induction. Cover each resulting factor by a Noetherian domain and take the product of the surjections.

## From finite covers to a single cover

Let a finite product surject onto a nonzero connected ring R. The coordinate idempotents map to idempotents, are pairwise orthogonal, and sum to one. Exactly one maps to one. Thus the homomorphism factors through projection to that coordinate, which still surjects onto R. The zero ring is covered by the integers.

The product-of-fields obstruction in the earlier discussion concerns a single covering domain for a disconnected ring. It does not give a connected counterexample. [Original counterexample](https://mathoverflow.net/a/162218)

## Lean files

- [Reduction](Reduction.lean) assembles the product of the covering maps. The two formal steps are finite connected decomposition and the existence of a domain cover for a connected ring.
- [Decomposition](Decomposition.lean) proves the first step.
- [Converse](Converse.lean) proves the reverse implication, including factorization of the original map and the zero-ring case.
- [Parent statement](Statement.lean) reproduces the exact merged project statement.
