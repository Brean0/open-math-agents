import OMAStatements.S_arxiv_2611_31067

/-!
# A ternary Legendre pair of length 41

Source: https://arxiv.org/abs/2611.31067
Credit: @Brean0

Each entry is the standard complex additive character of its displayed
exponent modulo three. At every nonzero shift the two exponent words have
combined difference multiplicities 26, 28, and 28. Character orthogonality
therefore gives combined periodic autocorrelation −2.
-/

namespace TernaryLegendre41
open OMA.S_arxiv_2611_31067
open scoped BigOperators

/-- Exponents of the first word, in index order from zero. -/
def exponentsA (i : ZMod 41) : ZMod 3 :=
  ([0, 0, 1, 0, 1, 2, 0, 2, 2, 0, 1, 2, 1, 0, 0, 2, 2, 1, 2, 1, 1, 1, 1, 2, 1, 2, 2, 0, 0, 1, 2, 1, 0, 2, 2, 0, 2, 1, 0, 1, 0] : List (ZMod 3))[i.val]!

/-- Exponents of the second word, in index order from zero. -/
def exponentsB (i : ZMod 41) : ZMod 3 :=
  ([0, 0, 0, 0, 1, 2, 2, 1, 1, 0, 2, 2, 2, 1, 0, 1, 2, 1, 0, 2, 1, 1, 2, 0, 1, 2, 1, 0, 1, 2, 2, 2, 0, 1, 1, 2, 2, 1, 0, 0, 0] : List (ZMod 3))[i.val]!

/-- Number of positions with a given ordered exponent difference. -/
def differenceCount (u : ZMod 41 → ZMod 3) (s : ZMod 41) (d : ZMod 3) : ℕ :=
  (Finset.univ.filter fun i => u i - u (i + s) = d).card

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem count_certificate : ∀ s : ZMod 41, s ≠ 0 → ∀ d : ZMod 3,
    differenceCount exponentsA s d + differenceCount exponentsB s d =
      if d = 0 then 26 else 28 := by
  decide

private noncomputable def χ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar

private lemma char_cube (x : ZMod 3) : (χ x)^3 = 1 := by
  rw [← χ.map_nsmul_eq_pow, nsmul_eq_mul]
  rw [ZMod.natCast_self, zero_mul, χ.map_zero_eq_one]

private lemma char_sum : ∑ d : ZMod 3, χ d = 0 := by
  apply AddChar.sum_eq_zero_of_ne_one
  apply (AddChar.zmod_char_ne_one_iff 3 χ).mpr
  intro h
  exact one_ne_zero (((ZMod.isPrimitive_stdAddChar 3).zmod_char_eq_one_iff 3 1).mp h)

private lemma grouped_correlation (u : ZMod 41 → ZMod 3) (s : ZMod 41) :
    periodicAutocorrelation (fun i => χ (u i)) s =
      ∑ d : ZMod 3, (differenceCount u s d : ℂ) * χ d := by
  classical
  let diff := fun i => u i - u (i+s)
  calc
    _ = ∑ i, χ (diff i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [diff, sub_eq_add_neg, χ.map_add_eq_mul, χ.map_neg_eq_conj]
      rfl
    _ = ∑ i : ZMod 41, ∑ d : ZMod 3, if diff i = d then χ d else 0 := by
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, diff, differenceCount]

/-- Explicit complex sequences satisfying the upstream Legendre-pair predicate
at length 41. -/
theorem length41 :
    ∃ A B : ZMod 41 → ℂ,
      (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s : ZMod 41, s ≠ 0 →
        periodicAutocorrelation A s + periodicAutocorrelation B s = -2 := by
  refine ⟨fun i => χ (exponentsA i), fun i => χ (exponentsB i),
    fun _ => ⟨char_cube _, char_cube _⟩, ?_⟩
  intro s hs
  rw [grouped_correlation, grouped_correlation, ← Finset.sum_add_distrib]
  calc
    _ = ∑ d : ZMod 3, (28 * χ d - if d = 0 then 2 else 0) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← add_mul, ← Nat.cast_add, count_certificate s hs d]
      by_cases hd : d = 0
      · norm_num [hd, χ.map_zero_eq_one]
      · simp [hd]
    _ = -2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, char_sum]
      simp

end TernaryLegendre41
