import Mathlib

/-!
# Two nonattacking directed edges in nested symmetric boards

For zero-one boards the weighted sums below count choices of squares. Indexing
by the row of the first square and then by its column makes both forbidden
coordinates explicit. Symmetry identifies row degrees with column degrees.
-/

namespace ToeplitzRookPair

open Finset

variable {ι : Type*} [Fintype ι]

def score (u v : ι → ℤ) : ℤ :=
  (∑ i, u i) * (∑ j, v j) - 2 * ∑ i, u i * v i + ∑ i, u i

private lemma left_form (u v : ι → ℤ) :
    score u v = ∑ i, u i * ((∑ j, v j) - 2*v i + 1) := by
  unfold score
  simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  congr 2
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

private lemma right_form (u v : ι → ℤ) :
    score u v = (∑ i, v i * ((∑ j, u j) - 2*u i)) + ∑ i, u i := by
  unfold score
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [mul_comm (∑ i, u i) (∑ i, v i)]
  congr 2
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Increasing row degrees in both colors increases the disjoint-pair count.
Only the old second board and the new first board need the degree bound. -/
theorem score_mono {u u' v v' : ι → ℤ}
    (hu : ∀ i, u i ≤ u' i) (hv : ∀ i, v i ≤ v' i)
    (bv : ∀ i, 2*v i ≤ ∑ j, v j) (bu : ∀ i, 2*u' i ≤ ∑ j, u' j) :
    score u v ≤ score u' v' := by
  calc
    score u v ≤ score u' v := by
      rw [left_form u v, left_form u' v]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hu i) (by linarith [bv i])
    _ ≤ score u' v' := by
      rw [right_form u' v, right_form u' v']
      exact add_le_add_left (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hv i) (sub_nonneg.mpr (bu i))) _

def degree (A : ι → ι → ℤ) (i : ι) : ℤ := ∑ j, A i j

/-- The weighted count of ordered positions with different rows and different columns. -/
def pairs [DecidableEq ι] (A B : ι → ι → ℤ) : ℤ :=
  ∑ i, ∑ j, A i j * ∑ k ∈ univ.erase i, ∑ l ∈ univ.erase j, B k l

/-- Each edge incident to one vertex contributes the reverse edge to another row. -/
theorem degree_bound (A : ι → ι → ℤ) (ha : ∀ i j, 0 ≤ A i j)
    (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (i : ι) :
    2 * degree A i ≤ ∑ j, degree A j := by
  classical
  have hj (j : ι) : A i j ≤ degree A j := by
    rw [hs i j]
    exact single_le_sum (f := A j) (fun t _ => ha j t) (mem_univ i)
  have he := sum_le_sum (s := univ.erase i) (fun j _ => hj j)
  rw [sum_erase_eq_sub (mem_univ i), sum_erase_eq_sub (mem_univ i), hz, sub_zero] at he
  change degree A i ≤ _ at he
  linarith

private lemma allowed (B : ι → ι → ℤ) [DecidableEq ι]
    (hs : ∀ i j, B i j = B j i) (i j : ι) :
    (∑ k ∈ univ.erase i, ∑ l ∈ univ.erase j, B k l) =
      (∑ k, degree B k) - degree B i - degree B j + B i j := by
  have hcol : (∑ k, B k j) = degree B j := sum_congr rfl (fun k _ => hs k j)
  simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib]
  rw [hcol]
  unfold degree
  ring

/-- For nested unsigned boards, Aᵢⱼ Bᵢⱼ = Aᵢⱼ accounts for the unique common
forbidden square. The resulting formula is xy − 2 ∑ uᵢvᵢ + x. -/
theorem pairs_eq_score [DecidableEq ι] (A B : ι → ι → ℤ)
    (asymm : ∀ i j, A i j = A j i) (bsymm : ∀ i j, B i j = B j i)
    (nested : ∀ i j, A i j * B i j = A i j) :
    pairs A B = score (degree A) (degree B) := by
  have hcol (j : ι) : (∑ i, A i j) = degree A j := sum_congr rfl (fun i _ => asymm i j)
  have cross : (∑ i, ∑ j, A i j * degree B j) = ∑ j, degree A j * degree B j := by
    rw [sum_comm]
    simp_rw [← sum_mul, hcol]
  unfold pairs score
  simp_rw [allowed B bsymm]
  simp only [mul_add, mul_sub, nested, sum_add_distrib, sum_sub_distrib]
  rw [cross]
  simp_rw [← sum_mul]
  unfold degree
  ring

/-- Ordered two-color rook counts for two nested board pairs, compared using
only row-degree domination. Both graphs in each pair are symmetric. -/
theorem pairs_mono [DecidableEq ι] (A B A' B' : ι → ι → ℤ)
    (asymm : ∀ i j, A i j = A j i) (bsymm : ∀ i j, B i j = B j i)
    (asymm' : ∀ i j, A' i j = A' j i) (bsymm' : ∀ i j, B' i j = B' j i)
    (nested : ∀ i j, A i j * B i j = A i j)
    (nested' : ∀ i j, A' i j * B' i j = A' i j)
    (hb : ∀ i j, 0 ≤ B i j) (ha' : ∀ i j, 0 ≤ A' i j)
    (hz : ∀ i, B i i = 0) (hz' : ∀ i, A' i i = 0)
    (hu : ∀ i, degree A i ≤ degree A' i) (hv : ∀ i, degree B i ≤ degree B' i) :
    pairs A B ≤ pairs A' B' := by
  rw [pairs_eq_score A B asymm bsymm nested, pairs_eq_score A' B' asymm' bsymm' nested']
  exact score_mono hu hv (degree_bound B hb bsymm hz) (degree_bound A' ha' asymm' hz')

end ToeplitzRookPair

#print axioms ToeplitzRookPair.score_mono
#print axioms ToeplitzRookPair.degree_bound
#print axioms ToeplitzRookPair.pairs_eq_score

#print axioms ToeplitzRookPair.pairs_mono
