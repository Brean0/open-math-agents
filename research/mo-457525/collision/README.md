# Lean verification of the box-collision estimate

For independent vectors with the same law, the probability that both fall in one of K disjoint measurable boxes equals the sum of the squared box probabilities. If their total mass is at least c, then this probability is at least c²/K. The module proves these statements, bounds the number and diameter of the grid boxes in the random-walk argument, and derives its explicit collision probability. The annulus estimate and the probabilistic passage to infinitely many small angles are given in the [complete written proof](../README.md).

Compile Collision.lean with the project’s Mathlib toolchain. The axiom list for the principal theorems appears in collision-audit.txt.
