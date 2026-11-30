import Mathlib

/-!
# Finite box collisions for two independent copies

The sets may include the annulus cutoff, so their total mass may be less than one.
The finite-dimensional estimates use the Euclidean metric.
-/

namespace WalkAngleCollision

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Function

/-- Cauchy–Schwarz with a lower bound on the retained mass. -/
theorem sum_squares_lower {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (hmass : c ≤ ∑ j, p j) :
    c ^ 2 / Fintype.card ι ≤ ∑ j, (p j) ^ 2 := by
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card ι)).mpr
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p (fun _ => (1 : ℝ))
  exact (pow_le_pow_left₀ hc hmass 2).trans (by simpa using hcs)

/-- The probability of hitting the same retained box is the sum of squared box masses. -/
theorem iid_same_box {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure E} [IsProbabilityMeasure ν]
    {X Y : Ω → E} (hX : HasLaw X ν μ) (hY : HasLaw Y ν μ) (hind : IndepFun X Y μ)
    (B : ι → Set E) (hm : ∀ j, MeasurableSet (B j)) (hd : Pairwise (Disjoint on B)) :
    μ.real {ω | ∃ j, X ω ∈ B j ∧ Y ω ∈ B j} = ∑ j, (ν.real (B j))^2 := by
  let C (j : ι) := B j ×ˢ B j
  have hC (j : ι) : MeasurableSet (C j) := (hm j).prod (hm j)
  have hdis : Pairwise (Disjoint on C) := fun i j hij => Set.disjoint_prod.mpr (.inl (hd hij))
  have h := (hind.hasLaw_prod hX hY).measureReal_eq
    (p := fun z : E × E => z ∈ ⋃ j, C j) (MeasurableSet.iUnion hC)
  simp only [Set.ofPred_mem_eq] at h
  rw [measureReal_iUnion_fintype hdis hC] at h
  simpa [C, measureReal_prod_prod, sq] using h

/-- An independently sampled pair collides with probability at least c² divided
by the number of boxes whenever the retained region has law at least c. -/
theorem iid_collision_lower {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure E} [IsProbabilityMeasure ν] {X Y : Ω → E} (hX : HasLaw X ν μ)
    (hY : HasLaw Y ν μ) (hind : IndepFun X Y μ) (B : ι → Set E)
    (hm : ∀ j, MeasurableSet (B j)) (hd : Pairwise (Disjoint on B))
    {c : ℝ} (hc : 0 ≤ c) (hmass : c ≤ ν.real (⋃ j, B j)) :
    c^2 / Fintype.card ι ≤ μ.real {ω | ∃ j, X ω ∈ B j ∧ Y ω ∈ B j} := by
  rw [iid_same_box hX hY hind B hm hd]
  apply sum_squares_lower _ hc
  rwa [measureReal_iUnion_fintype hd hm] at hmass

/-- Subdivisions per coordinate at block k in dimension d. -/
noncomputable def meshCount (k d : ℕ) : ℕ := ⌈(k : ℝ) ^ (d : ℝ)⁻¹⌉₊

/-- The grid indices form at most 2^d k boxes. -/
theorem grid_card {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    Fintype.card (Fin d → Fin (meshCount k d)) ≤ 2^d * k := by
  let r := (k : ℝ) ^ (d : ℝ)⁻¹
  have hr : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hk) (by positivity)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ r by linarith)
  have hbound : (⌈r⌉₊ : ℝ) ≤ 2*r := by linarith
  have hpow := pow_le_pow_left₀ (by positivity) hbound d
  have hrpow : r ^ d = k := Real.rpow_inv_natCast_pow (by positivity) hd.ne'
  rw [mul_pow, hrpow] at hpow
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact_mod_cast hpow

/-- Two points in a shared box of side 2A/meshCount have Euclidean distance at
most 2A√d / k^(1/d). This holds for any choice of disjoint box boundaries. -/
theorem shared_box_distance {k d : ℕ} (hk : 0 < k) {A : ℝ} (hA : 0 ≤ A)
    {x y : EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, dist (x i) (y i) ≤ 2*A / meshCount k d) :
    dist x y ≤ 2*A*Real.sqrt d / ((k : ℝ) ^ (d : ℝ)⁻¹) := by
  let r := (k : ℝ) ^ (d : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (by exact_mod_cast hk) _
  have hm : r ≤ (meshCount k d : ℝ) := Nat.le_ceil r
  let s := 2*A/r
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hcoord (i : Fin d) : dist (x i) (y i) ≤ s :=
    (h i).trans (div_le_div_of_nonneg_left (by positivity) hr hm)
  have hsq : dist x y ^ 2 ≤ (d:ℝ)*s^2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => pow_le_pow_left₀ dist_nonneg (hcoord i) 2)
  have hdist : dist x y ≤ Real.sqrt d * s := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hs)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq
  convert hdist using 1
  dsimp [s,r]
  ring

/-- Membership in a common closed coordinate box supplies the required widths.
Half-open cells inherit this estimate from their closed bounding boxes. -/
theorem box_diameter {k d : ℕ} (hk : 0 < k) {A : ℝ} (hA : 0 ≤ A)
    (lo : Fin d → ℝ) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, x i ∈ Icc (lo i) (lo i + 2*A / meshCount k d))
    (hy : ∀ i, y i ∈ Icc (lo i) (lo i + 2*A / meshCount k d)) :
    dist x y ≤ 2*A*Real.sqrt d / ((k : ℝ) ^ (d : ℝ)⁻¹) := by
  apply shared_box_distance hk hA
  intro i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]

/-- The collision estimate for block k, with retained (annular) mass at least b/2. -/
theorem grid_collision_lower {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {k d : ℕ} (hk : 0 < k) (hdim : 0 < d) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure E} [IsProbabilityMeasure ν] {X Y : Ω → E} (hX : HasLaw X ν μ)
    (hY : HasLaw Y ν μ) (hind : IndepFun X Y μ)
    (B : (Fin d → Fin (meshCount k d)) → Set E) (hm : ∀ j, MeasurableSet (B j))
    (hd : Pairwise (Disjoint on B)) {b : ℝ} (hb : 0 ≤ b)
    (hmass : b / 2 ≤ ν.real (⋃ j, B j)) :
    b^2 / (2^(d+2) * k) ≤ μ.real {ω | ∃ j, X ω ∈ B j ∧ Y ω ∈ B j} := by
  let : NeZero (meshCount k d) :=
    ⟨(Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk : 0 < (k : ℝ)) _)).ne'⟩
  have hlower := iid_collision_lower hX hY hind B hm hd (by positivity) hmass
  let N := Fintype.card (Fin d → Fin (meshCount k d))
  have hN : 0 < (N : ℝ) := by exact_mod_cast Fintype.card_pos
  have hbound : (N : ℝ) ≤ (2:ℝ)^d * k := by exact_mod_cast grid_card hk hdim
  calc
    b^2 / (2^(d+2) * k) = (b/2)^2 / (2^d * k) := by
      rw [pow_add]
      ring
    _ ≤ (b/2)^2 / N := div_le_div_of_nonneg_left (sq_nonneg _) hN hbound
    _ ≤ _ := hlower

#print axioms iid_same_box
#print axioms iid_collision_lower
#print axioms grid_card
#print axioms box_diameter
#print axioms grid_collision_lower

end WalkAngleCollision
