import OMAStatements.S_mo_468731
import Mathlib

/-!
# The exponential rate of a random walk above a square-root barrier

Source: https://mathoverflow.net/questions/468731
Credit: @Brean0

Independent copies of a successful block can be interleaved after translating the
first coordinate. Exponential memorylessness gives the exact translation cost.
This yields convergence of the cost per step. A finite exponential-moment bound
using the decreasing slopes of the barrier makes the limiting cost positive.
-/

section

namespace ExponentialBarrier
open OMA.S_mo_468731
open Finset

noncomputable def barrier (n k : ℕ) : ℝ := k + Real.sqrt k * Real.sqrt n

noncomputable def increment (n i : ℕ) : ℝ :=
  1 + Real.sqrt n / (Real.sqrt ((i : ℝ) + 1) + Real.sqrt i)

noncomputable def tilt (n i : ℕ) : ℝ := 1 - (increment n i)⁻¹

lemma increment_succ (n i : ℕ) :
    increment n i = barrier n (i + 1) - barrier n i := by
  have hi : 0 < Real.sqrt ((i : ℝ) + 1) + Real.sqrt i := by positivity
  have h₁ := Real.sq_sqrt (show 0 ≤ (i : ℝ) + 1 by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ (i : ℝ) by positivity)
  have eq : (Real.sqrt ((i : ℝ) + 1) - Real.sqrt i) *
      (Real.sqrt ((i : ℝ) + 1) + Real.sqrt i) = 1 := by nlinarith
  have hdiv : Real.sqrt n / (Real.sqrt ((i : ℝ) + 1) + Real.sqrt i) =
      Real.sqrt n * (Real.sqrt ((i : ℝ) + 1) - Real.sqrt i) := by
    apply (div_eq_iff hi.ne').mpr
    rw [mul_assoc, eq, mul_one]
  simp only [increment, barrier, Nat.cast_add, Nat.cast_one, hdiv]
  ring

lemma increment_ge_one (n i : ℕ) : 1 ≤ increment n i := by
  unfold increment
  have : 0 ≤ Real.sqrt n / (Real.sqrt ((i : ℝ) + 1) + Real.sqrt i) := by positivity
  linarith

lemma increment_antitone (n : ℕ) : Antitone (increment n) := by
  intro i j hij
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold increment
  apply add_le_add_right
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
  exact add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt h)

lemma tilt_antitone (n : ℕ) : Antitone (tilt n) := by
  intro i j hij
  apply sub_le_sub_left
  exact inv_anti₀ (by linarith [increment_ge_one n j]) (increment_antitone n hij)

lemma tilt_nonneg (n i : ℕ) : 0 ≤ tilt n i := by
  have h := increment_ge_one n i
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)

lemma tilt_lt_one (n i : ℕ) : tilt n i < 1 := by
  have h : 0 < (increment n i)⁻¹ := inv_pos.mpr (by linarith [increment_ge_one n i])
  unfold tilt
  linarith

lemma prefix_range {n : ℕ} (x : Fin n → ℝ) (v : ℕ → ℝ)
    (hv : ∀ i : Fin n, v i = x i) {k : ℕ} (hk : k ≤ n) :
    prefixSum x k = ∑ i ∈ range k, v i := by
  unfold prefixSum
  simp_rw [← hv]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then v i else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp
  omega

/-- Summation by parts in inequality form for nonnegative prefix surpluses. -/
lemma weighted_differences (w f : ℕ → ℝ) (hw : Antitone w) (hz : f 0 = 0)
    (n : ℕ) (hf : ∀ k ≤ n, 0 ≤ f k) :
    w n * f n ≤ ∑ i ∈ range n, w i * (f (i + 1) - f i) := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    have a := ih (fun k hk => hf k (by omega))
    have b := mul_le_mul_of_nonneg_right (hw (Nat.le_succ n)) (hf (n + 1) le_rfl)
    rw [sum_range_succ]
    linarith

/-- On the actual full-prefix barrier event, the optimal finite exponential
tilt has a nonnegative weighted surplus. -/
theorem weighted_surplus {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ barrierEvent n) :
    0 ≤ ∑ i : Fin n, tilt n i * (x i - increment n i) := by
  let v := fun i : ℕ => if h : i < n then x ⟨i, h⟩ else 0
  have hv (i : Fin n) : v i = x i := by simp [v, i.isLt]
  let f := fun k : ℕ => (∑ i ∈ range k, v i) - barrier n k
  have hz : f 0 = 0 := by simp [f, barrier]
  have hf (k : ℕ) (hk : k ≤ n) : 0 ≤ f k := by
    rcases k with _ | k
    · exact hz.ge
    · exact sub_nonneg.mpr ((prefix_range x v hv hk) ▸ (hx _ (by omega) hk))
  have h := (mul_nonneg (tilt_nonneg n n) (hf n le_rfl)).trans
    (weighted_differences (tilt n) f (tilt_antitone n) hz n hf)
  have diff (i : ℕ) : f (i+1) - f i = v i - increment n i := by
    simp only [f, sum_range_succ, increment_succ]
    ring
  simp_rw [diff] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [hv] using h

end ExponentialBarrier

end

section

namespace ExponentialBarrier

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_468731
open scoped ENNReal

noncomputable def test (d x : ℝ) : ℝ := Real.exp ((1 - d⁻¹) * (x - d))
noncomputable def cost (d : ℝ) : ℝ := d - 1 - Real.log d

private lemma pdf_measurable (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

/-- Tilting one exponential increment by its supporting linear functional changes its
rate to the reciprocal slope. The remaining constant is the exponential of minus its cost. -/
lemma tilted_density {d : ℝ} (hd : 0 < d) (x : ℝ) :
    exponentialPDF 1 x * ENNReal.ofReal (test d x) =
    ENNReal.ofReal (Real.exp (-cost d)) * exponentialPDF d⁻¹ x := by
  rcases lt_or_ge x 0 with hx | hx
  · simp [exponentialPDF_of_neg hx]
  rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx, one_mul, one_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  unfold test cost
  have h : -(d - 1 - Real.log d) = Real.log d + (1-d) := by ring
  rw [h, Real.exp_add, Real.exp_log hd]
  calc
    _ = Real.exp ((1-d) + -(d⁻¹*x)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    _ = _ := by
      rw [Real.exp_add]
      field_simp

lemma tilted_moment {d : ℝ} (hd : 0 < d) :
    ∫⁻ x, ENNReal.ofReal (test d x) ∂expMeasure 1 = ENNReal.ofReal (Real.exp (-cost d)) := by
  change (∫⁻ x, ENNReal.ofReal (test d x) ∂volume.withDensity (exponentialPDF 1)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (pdf_measurable _) (by unfold test; fun_prop)]
  simp only [Pi.mul_apply, tilted_density hd]
  rw [lintegral_const_mul _ (pdf_measurable _), lintegral_exponentialPDF_eq_one (inv_pos.mpr hd),
    mul_one]

lemma integrable_test {d : ℝ} (hd : 0 < d) : Integrable (test d) (expMeasure 1) := by
  refine ⟨by unfold test; fun_prop, (hasFiniteIntegral_iff_ofReal ?_).mpr ?_⟩
  · exact Eventually.of_forall fun _ => (Real.exp_pos _).le
  · rw [tilted_moment hd]
    exact ENNReal.ofReal_lt_top

lemma integral_test {d : ℝ} (hd : 0 < d) :
    ∫ x, test d x ∂expMeasure 1 = Real.exp (-cost d) := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := test d) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (integrable_test hd).aestronglyMeasurable, tilted_moment hd]
  exact ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- Optimal finite Chernoff bound for the probability in the submitted statement. -/
theorem probability_upper (n : ℕ) :
    barrierProbability n ≤ Real.exp (-(∑ i : Fin n, cost (increment n i))) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let f := fun (x : Fin n → ℝ) => ∏ i : Fin n, test (increment n i) (x i)
  let μ := Measure.pi (fun _ : Fin n => expMeasure 1)
  have hi (i : Fin n) : 0 < increment n i := lt_of_lt_of_le zero_lt_one (increment_ge_one _ _)
  have hprod : Integrable f μ := Integrable.fintype_prod (fun i => integrable_test (hi i))
  have hset : barrierEvent n ⊆ {x | 1 ≤ f x} := by
    intro x hx
    change 1 ≤ ∏ i : Fin n, Real.exp (tilt n i * (x i - increment n i))
    rw [← Real.exp_sum]
    exact Real.one_le_exp (weighted_surplus hx)
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := f) (Eventually.of_forall fun x => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    hprod 1
  calc
    barrierProbability n ≤ μ.real {x | 1 ≤ f x} := measureReal_mono hset
    _ ≤ ∫ x, f x ∂μ := by simpa using hmark
    _ = ∏ i : Fin n, ∫ x, test (increment n i) x ∂expMeasure 1 :=
      integral_fintype_prod_eq_prod _
    _ = ∏ i : Fin n, Real.exp (-cost (increment n i)) := by
      simp_rw [integral_test (hi _)]
    _ = _ := by rw [← Real.exp_sum, Finset.sum_neg_distrib]

end ExponentialBarrier

end

section

open Finset OMA.S_mo_468731
namespace ExponentialBarrier

def row {m q : ℕ} (x : Fin (m*q) → ℝ) (r : Fin q) (i : Fin m) : ℝ :=
  x (finProdFinEquiv (i,r))

/-- Number of visits to a row during the first k steps of round-robin scanning. -/
def visits {q : ℕ} (k : ℕ) (r : Fin q) : ℕ :=
  k/q + if r.val < k%q then 1 else 0

lemma visit_lt {m q : ℕ} (i : Fin m) (r : Fin q) (k : ℕ) :
    (finProdFinEquiv (i,r)).val < k ↔ i.val < visits k r := by
  change r.val + q*i.val < k ↔ _
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have e := Nat.mod_add_div k q
  have rem := Nat.mod_lt k hq
  unfold visits
  by_cases h : i.val < k/q
  · have h' := Nat.mul_le_mul_left q (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h'
    split_ifs <;> omega
  · by_cases eq : i.val = k/q
    · rw [eq]
      split_ifs <;> omega
    · have h' := Nat.mul_le_mul_left q (show k/q+1 ≤ i.val by omega)
      rw [Nat.mul_succ] at h'
      split_ifs <;> omega

lemma visits_le {m q k : ℕ} (hk : k ≤ m*q) (r : Fin q) : visits k r ≤ m := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) r.isLt
  by_cases e : k = m*q
  · simp [e, visits, Nat.mul_div_cancel _ hq, Nat.mul_mod_left]
  · have h := (Nat.div_lt_iff_lt_mul hq).mpr (show k < m*q by omega)
    unfold visits
    split_ifs <;> omega

lemma sum_visits {q k : ℕ} (hq : 0 < q) : ∑ r : Fin q, visits k r = k := by
  simp only [visits, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have rem := Nat.mod_lt k hq
  have e : ∑ r : Fin q, (if r.val < k%q then 1 else 0 : ℕ) = k%q := by
    rw [Fin.sum_univ_eq_sum_range (fun r => if r < k%q then 1 else 0)]
    rw [← Finset.sum_filter]
    have hr : (range q).filter (fun r => r < k%q) = range (k%q) := by
      ext r
      simp
      omega
    simp [hr]
  rw [e, Nat.div_add_mod]

lemma prefix_rows {m q : ℕ} (x : Fin (m*q) → ℝ) (k : ℕ) :
    prefixSum x k = ∑ r : Fin q, prefixSum (row x r) (visits k r) := by
  unfold prefixSum
  rw [← finProdFinEquiv.sum_comp (fun i : Fin (m*q) => if i.val < k then x i else 0),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [visit_lt, row]

lemma sqrt_loss {q m k : ℕ} (hq : 0 < q) :
    Real.sqrt k * Real.sqrt (m*q : ℕ) ≤
      q * Real.sqrt m * (Real.sqrt (k/q : ℕ) + 1) := by
  have rem := Nat.mod_lt k hq
  have e := Nat.mod_add_div k q
  have hk : k ≤ q*(k/q+1) := by rw [Nat.mul_succ]; omega
  have hs := Real.sqrt_le_sqrt (show (k:ℝ) ≤ (q:ℝ)*((k/q:ℕ)+1 : ℝ) by exact_mod_cast hk)
  rw [Real.sqrt_mul (by positivity)] at hs
  have hs' : Real.sqrt ((k/q:ℕ)+1 : ℝ) ≤ Real.sqrt (k/q:ℕ) + 1 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt (show 0 ≤ ((k/q:ℕ):ℝ) by positivity),
          Real.sqrt_nonneg ((k/q:ℕ):ℝ)]
  rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
  have hh := mul_le_mul_of_nonneg_right
    (hs.trans (mul_le_mul_of_nonneg_left hs' (Real.sqrt_nonneg _)))
    (show 0 ≤ Real.sqrt m * Real.sqrt q by positivity)
  calc
    _ ≤ _ := hh
    _ = (Real.sqrt q)^2 * Real.sqrt m * (Real.sqrt (k/q:ℕ)+1) := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

lemma prefix_add {n : ℕ} (x : Fin n → ℝ) (u : Fin n) (T : ℝ) {k : ℕ} (hu : u.val < k) :
    prefixSum (Function.update x u (x u + T)) k = prefixSum x k + T := by
  unfold prefixSum
  have h (i : Fin n) :
      (if i.val < k then Function.update x u (x u + T) i else 0) =
      (if i.val < k then x i else 0) + (if i=u then T else 0) := by
    by_cases e : i=u
    · subst i
      simp [hu]
    · simp [e]
  simp_rw [h]
  simp [sum_add_distrib]

theorem interleave_success {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (x : Fin (m*q) → ℝ) (hrows : ∀ r, row x r ∈ barrierEvent m) :
    Function.update x ⟨0,Nat.mul_pos hm hq⟩ (x ⟨0,Nat.mul_pos hm hq⟩ + q*Real.sqrt m)
      ∈ barrierEvent (m*q) := by
  intro k hk hkm
  rw [prefix_add _ _ _ hk, prefix_rows]
  have hb (r : Fin q) : (visits k r : ℝ) + Real.sqrt (k/q : ℕ) * Real.sqrt m ≤
      prefixSum (row x r) (visits k r) := by
    have hvr : k/q ≤ visits k r := by unfold visits; omega
    have h0 : (visits k r : ℝ) + Real.sqrt (visits k r) * Real.sqrt m ≤
        prefixSum (row x r) (visits k r) := by
      rcases hz : visits k r with _ | b
      · simp [prefixSum]
      · exact hrows r _ (by omega) (hz ▸ visits_le hkm r)
    apply le_trans _ h0
    gcongr
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hb r)
  have counts : ∑ r : Fin q, (visits k r : ℝ) = k := by exact_mod_cast sum_visits (k:=k) hq
  rw [sum_add_distrib, counts] at hs
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith [sqrt_loss (m:=m) (k:=k) hq]

end ExponentialBarrier

end

section

open MeasureTheory ProbabilityTheory OMA.S_mo_468731 Set Filter
namespace ExponentialBarrier

noncomputable abbrev iid (n : ℕ) := Measure.pi (fun _ : Fin n => expMeasure 1)
local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

lemma barrier_measurable (n : ℕ) : MeasurableSet (barrierEvent n) := by
  unfold barrierEvent
  simp only [ofPred_forall]
  refine MeasurableSet.iInter (fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const ?_)
  unfold prefixSum
  have part (i : Fin n) : Measurable (fun x : Fin n → ℝ => if i.val < k then x i else 0) := by
    by_cases h : i.val < k
    · simp only [if_pos h]
      exact measurable_pi_apply i
    · simp only [if_neg h]
      exact measurable_const
  fun_prop

lemma measurable_rows {m q : ℕ} :
    MeasurableSet {x : Fin (m*q) → ℝ | ∀ r : Fin q, row x r ∈ barrierEvent m} := by
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro r
  exact (barrier_measurable m).preimage (measurable_pi_iff.mpr (fun i => measurable_pi_apply _))

def flatten {m q : ℕ} (z : Fin q → Fin m → ℝ) (t : Fin (m*q)) : ℝ :=
  z (finProdFinEquiv.symm t).2 (finProdFinEquiv.symm t).1

lemma measurePreserving_flatten (m q : ℕ) :
    MeasurePreserving (@flatten m q) (Measure.pi fun _ : Fin q => iid m) (iid (m*q)) := by
  have hh : Measurable (@flatten m q) := by unfold flatten; fun_prop
  refine ⟨hh, (Measure.pi_eq ?_).symm⟩
  intro s hs
  have e : @flatten m q ⁻¹' (univ.pi s) =
      univ.pi (fun r : Fin q => univ.pi (fun i : Fin m => s (finProdFinEquiv (i,r)))) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hz r i
      simpa [flatten] using hz (finProdFinEquiv (i,r))
    · intro hz t
      have h := hz (finProdFinEquiv.symm t).2 (finProdFinEquiv.symm t).1
      change flatten z t ∈ s (finProdFinEquiv (finProdFinEquiv.symm t)) at h
      rw [finProdFinEquiv.apply_symm_apply t] at h
      exact h
  rw [Measure.map_apply hh (.univ_pi hs), e, Measure.pi_pi]
  simp only [iid, Measure.pi_pi]
  rw [Finset.prod_comm, ← finProdFinEquiv.prod_comp (fun i => (expMeasure 1) (s i)),
    Fintype.prod_prod_type]

lemma rows_probability (m q : ℕ) :
    (iid (m*q)).real {x | ∀ r : Fin q, row x r ∈ barrierEvent m} = (barrierProbability m)^q := by
  have e : @flatten m q ⁻¹' {x | ∀ r : Fin q, row x r ∈ barrierEvent m} =
      univ.pi (fun _ : Fin q => barrierEvent m) := by
    ext z
    have he (r : Fin q) : row (flatten z) r = z r := by
      funext i
      unfold row flatten
      rw [Equiv.symm_apply_apply]
    simp [he]
  rw [measureReal_def, ← (measurePreserving_flatten m q).measure_preimage
    measurable_rows.nullMeasurableSet, e, Measure.pi_pi]
  simp [barrierProbability, iid, measureReal_def]

theorem probability_antitone : Antitone barrierProbability := by
  apply antitone_nat_of_succ_le
  intro n
  let trunc := fun (x : Fin (n+1) → ℝ) (i : Fin n) => x i.castSucc
  have hp : MeasurePreserving trunc (iid (n+1)) (iid n) := by
    have e := (measurePreserving_snd (μ := expMeasure 1) (ν := iid n)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => expMeasure 1) (Fin.last n))
    convert e using 1
    funext x i
    change x i.castSucc = x ((Fin.last n).succAbove i)
    simp
  have sub : barrierEvent (n+1) ⊆ trunc ⁻¹' barrierEvent n := by
    intro x hx k hkp hk
    have eq : prefixSum x k = prefixSum (trunc x) k := by
      unfold prefixSum
      rw [Fin.sum_univ_castSucc]
      simp [trunc, Nat.not_lt.mpr hk]
    rw [← eq]
    apply le_trans _ (hx k hkp (by omega))
    gcongr
    exact Nat.le_succ n
  change (iid (n+1)).real (barrierEvent (n+1)) ≤ (iid n).real (barrierEvent n)
  simp only [measureReal_def]
  rw [← hp.measure_preimage (barrier_measurable n).nullMeasurableSet]
  exact measureReal_mono sub

end ExponentialBarrier

end

section

namespace ExponentialBarrier

open MeasureTheory ProbabilityTheory Set OMA.S_mo_468731
open scoped ENNReal NNReal

private noncomputable def decay (T : ℝ) : ℝ≥0 := ⟨Real.exp (-T), (Real.exp_pos _).le⟩

private theorem exp_cdf (x : ℝ) :
    (expMeasure 1).real (Iic x) = if 0 ≤ x then 1 - Real.exp (-x) else 0 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [← cdf_eq_real,cdf_expMeasure_eq one_pos]; simp

/-- The exponential law shifted up by T, after multiplication by exp(-T),
is exactly the original law above T. -/
theorem exp_shift {T : ℝ} (hT : 0 ≤ T) :
    (expMeasure 1).restrict (Ioi T) =
      decay T • (expMeasure 1).map (fun x : ℝ => x+T) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  apply Measure.ext_of_Iic
  intro x
  rw [← measureReal_eq_measureReal_iff]
  rw [measureReal_restrict_apply measurableSet_Iic,inter_comm,Ioi_inter_Iic,
    measureReal_nnreal_smul_apply,map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun y : ℝ => y+T) ⁻¹' Iic x = Iic (x-T) := by
    ext y; change y+T≤x ↔ y≤x-T; constructor <;> intro h <;> linarith
  rw [hpre,exp_cdf]
  by_cases hx : T ≤ x
  · rw [if_pos (by linarith),← Iic_sdiff_Iic,measureReal_sdiff (Iic_subset_Iic.mpr hx) measurableSet_Iic,
      exp_cdf,exp_cdf,if_pos (hT.trans hx),if_pos hT]
    change 1-Real.exp (-x)-(1-Real.exp (-T)) = Real.exp (-T)*(1-Real.exp (-(x-T)))
    rw [mul_sub,mul_one,← Real.exp_add]
    rw [show -T + -(x-T) = -x by ring]
    ring
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hx),measureReal_empty,if_neg (by linarith),mul_zero]

/-- Shifting one coordinate of independent exponential observations gives an exact
restricted product law. The translation need only preserve the inclusion of events
to obtain a lower bound for their real probabilities. -/
theorem shift_lower {n : ℕ} (u : Fin n) {T : ℝ} (hT : 0 ≤ T)
    {s t : Set (Fin n → ℝ)} (_hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ x∈s, Function.update x u (x u+T) ∈ t) :
    Real.exp (-T) * (Measure.pi fun _ : Fin n => expMeasure 1).real s ≤
      (Measure.pi fun _ : Fin n => expMeasure 1).real t := by
  classical
  let ν := expMeasure 1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure one_pos
  let μ := Measure.pi (fun _ : Fin n => ν)
  let f (i : Fin n) (x : ℝ) := if i=u then x+T else x
  let R (i : Fin n) : Set ℝ := if i=u then Ioi T else univ
  let F (x : Fin n → ℝ) (i : Fin n) := f i (x i)
  have hmeas (i : Fin n) : Measurable (f i) := by
    by_cases hi : i=u <;> simp [f,hi] <;> fun_prop
  have hF : Measurable F := measurable_pi_lambda _ (fun i => (hmeas i).comp (measurable_pi_apply i))
  have hmap : μ.map F = Measure.pi (fun i : Fin n => ν.map (f i)) :=
    Measure.pi_map_pi (fun i => (hmeas i).aemeasurable)
  have hprod : μ.restrict (univ.pi R) = decay T • μ.map F := by
    rw [hmap]
    change ((Measure.pi fun _ : Fin n => ν).restrict (univ.pi R)) = _
    rw [Measure.restrict_pi_pi]
    apply Measure.pi_eq
    intro z hz
    rw [Measure.smul_apply, Measure.pi_pi]
    have he (i : Fin n) : (ν.restrict (R i)) (z i) =
        (if i=u then ((decay T : ℝ≥0) : ℝ≥0∞) else 1) * (ν.map (f i)) (z i) := by
      by_cases hi : i=u
      · subst i
        simp only [R,f,if_pos rfl]
        rw [show ν.restrict (Ioi T)=decay T • ν.map (fun x : ℝ => x+T) from exp_shift hT]
        rfl
      · simp [R,f,hi]
    change (decay T) • (∏ i, (ν.map (f i)) (z i)) = ∏ i, (ν.restrict (R i)) (z i)
    simp_rw [he]
    rw [Finset.prod_mul_distrib]
    simp
    rfl
  have hsub : s ⊆ F ⁻¹' t := by
    intro x hx
    have hx' := h x hx
    have he : F x = Function.update x u (x u+T) := by
      ext i
      by_cases hi : i=u <;> simp [F,f,Function.update,hi]
    change F x ∈ t
    rw [he]
    exact hx'
  have h1 := measureReal_mono (μ:=μ) hsub
  have h2 : (decay T • μ.map F).real t ≤ μ.real t := by
    rw [← hprod,measureReal_restrict_apply ht]
    exact measureReal_mono inter_subset_left
  rw [measureReal_nnreal_smul_apply,map_measureReal_apply hF ht] at h2
  change Real.exp (-T)*μ.real s ≤ μ.real t
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans h2

/-- The one-observation barrier has positive probability. -/
theorem barrier_one_pos : 0 < barrierProbability 1 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ := Measure.pi (fun _ : Fin 1 => expMeasure 1)
  have hsub : univ.pi (fun _ : Fin 1 => Ioi (2:ℝ)) ⊆ barrierEvent 1 := by
    intro x hx k hk hk1
    have he : k=1 := by omega
    subst k
    have hx' := hx (0:Fin 1) (Set.mem_univ _)
    change 2 < x 0 at hx'
    norm_num [prefixSum]
    exact hx'.le
  have hmass := measureReal_mono (μ:=μ) hsub
  change 0 < μ.real (barrierEvent 1)
  apply lt_of_lt_of_le _ hmass
  unfold μ
  rw [measureReal_def,Measure.pi_pi]
  simp only [Fin.prod_univ_one]
  change 0 < (expMeasure 1).real (Ioi (2:ℝ))
  rw [← compl_Iic,measureReal_compl measurableSet_Iic,exp_cdf,if_pos (by norm_num)]
  simp
  positivity

end ExponentialBarrier

end

section

open MeasureTheory ProbabilityTheory OMA.S_mo_468731

namespace ExponentialBarrier

/-- Interleaving q independent copies with a single exponential head start. -/
theorem block_probability_lower {m q : ℕ} (hm : 0 < m) (hq : 0 < q) :
    Real.exp (-(q*Real.sqrt m)) * (barrierProbability m)^q ≤ barrierProbability (m*q) := by
  rw [← rows_probability m q]
  exact shift_lower ⟨0, Nat.mul_pos hm hq⟩ (by positivity)
    measurable_rows (barrier_measurable (m*q)) (fun x hx => interleave_success hm hq x hx)

end ExponentialBarrier

end

section

open Filter Topology Set

namespace ExponentialBarrier

/-- A repeated block of length m costs at most its own cost plus √m, per copy.
A monotone, nonnegative cost with this property has a limiting cost per step. -/
theorem block_cost_limit (a : ℕ → ℝ) (ha : Monotone a) (h0 : ∀ n, 0 ≤ a n)
    (block : ∀ m q : ℕ, 0 < m → 0 < q →
      a (m*q) ≤ (q:ℝ) * (a m + Real.sqrt m)) :
    ∃ C : ℝ, Tendsto (fun n : ℕ => a n / n) atTop (𝓝 C) := by
  let U : ℕ → ℝ := fun m => (a m + Real.sqrt m) / m
  let s : Set ℝ := {x | ∃ m : ℕ, 0 < m ∧ x = U m}
  have hne : s.Nonempty := ⟨U 1, 1, by decide, rfl⟩
  have hb : BddBelow s := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact div_nonneg (add_nonneg (h0 k) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n / n) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    apply hinv.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn'
    field_simp
    nlinarith [Real.sq_sqrt hn'.le]
  refine ⟨sInf s, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b h
    filter_upwards [hsqrt.eventually_lt_const (sub_pos.2 h),
                    eventually_gt_atTop (0:ℕ)] with n hδ hn
    have hinf : sInf s ≤ U n := csInf_le hb ⟨n, hn, rfl⟩
    dsimp [U] at hinf
    rw [add_div] at hinf
    linarith
  · intro b h
    obtain ⟨_, ⟨m, hm, rfl⟩, hm'⟩ := exists_lt_of_csInf_lt hne h
    let B := a m + Real.sqrt m
    have hB : 0 ≤ B := add_nonneg (h0 m) (Real.sqrt_nonneg _)
    have hmR : (0:ℝ) < m := by exact_mod_cast hm
    have err := (tendsto_const_div_atTop_nhds_zero_nat B).eventually_lt_const (sub_pos.2 hm')
    filter_upwards [err, eventually_gt_atTop (0:ℕ)] with n hnerr hn
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    let q := n / m + 1
    have hq : 0 < q := Nat.succ_pos _
    have hlen : n ≤ m*q := by
      dsimp [q]
      rw [Nat.mul_add, Nat.mul_one]
      have hd := Nat.mod_add_div n m
      have hr := Nat.mod_lt n hm
      omega
    have hdiv : ((n/m:ℕ):ℝ) * (m:ℝ) ≤ (n:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n m
    have hqr : (q:ℝ) ≤ (n:ℝ)/m + 1 := by
      dsimp [q]
      push_cast
      linarith [(le_div_iff₀ hmR).2 hdiv]
    have hc : a n ≤ ((n:ℝ)/m + 1)*B :=
      ((ha hlen).trans (block m q hm hq)).trans (mul_le_mul_of_nonneg_right hqr hB)
    have hu : a n / n ≤ U m + B / n := by
      calc a n / n ≤ ((n:ℝ)/m + 1)*B / n := div_le_div_of_nonneg_right hc hnR.le
           _ = U m + B / n := by dsimp [U, B]; field_simp
    linarith

/-- A uniform positive linear lower bound forces a positive limiting cost. -/
theorem block_cost_limit_positive (a : ℕ → ℝ) (ha : Monotone a) (h0 : ∀ n, 0 ≤ a n)
    (block : ∀ m q : ℕ, 0 < m → 0 < q → a (m*q) ≤ (q:ℝ) * (a m + Real.sqrt m))
    {c : ℝ} (hc : 0 < c) (hlinear : ∀ n : ℕ, 0 < n → c * n ≤ a n) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun n : ℕ => a n / n) atTop (𝓝 C) := by
  obtain ⟨C, hC⟩ := block_cost_limit a ha h0 block
  refine ⟨C, hc.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hC ?_), hC⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (le_div_iff₀ (by exact_mod_cast hn)).2 (hlinear n hn)


end ExponentialBarrier

end

section

open Filter Topology
open OMA.S_mo_468731

namespace ExponentialBarrier

lemma action_linear (n : ℕ) :
    cost (3/2) * n ≤ ∑ i : Fin n, cost (increment n i) := by
  have bound (i : Fin n) : cost (3/2) ≤ cost (increment n i) := by
    have hi : ((i:ℕ):ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hdpos : 0 < Real.sqrt (((i:ℕ):ℝ) + 1) + Real.sqrt (i:ℝ) := by positivity
    have h₁ := Real.sqrt_le_sqrt hi
    have h₂ := Real.sqrt_le_sqrt (show (i:ℝ) ≤ n by linarith)
    have hhalf : 1/2 ≤ Real.sqrt n / (Real.sqrt (((i:ℕ):ℝ) + 1) + Real.sqrt (i:ℝ)) :=
      (le_div_iff₀ hdpos).2 (by linarith)
    have hd : (3:ℝ)/2 ≤ increment n i := by dsimp [increment]; linarith
    have hdp : 0 < increment n i := by linarith
    have hl := Real.log_le_sub_one_of_pos (show 0 < increment n i / (3/2) by positivity)
    rw [Real.log_div hdp.ne' (by norm_num)] at hl
    dsimp [cost]
    linarith
  calc cost (3/2) * n = ∑ _ : Fin n, cost (3/2) := by simp [mul_comm]
       _ ≤ _ := Finset.sum_le_sum (fun i _ => bound i)

/-- The event's cost per step is strictly positive. -/
lemma cost_three_halves_pos : 0 < cost (3/2) := by
  unfold cost
  linarith [Real.log_lt_sub_one_of_pos (show (0:ℝ)<3/2 by norm_num)
    (show (3:ℝ)/2≠1 by norm_num)]

/-- Close the project's statement from the block argument and the first-step event. -/
theorem assemble (ha : Antitone barrierProbability) (h1 : 0 < barrierProbability 1)
    (blocks : ∀ m q : ℕ, 0 < m → 0 < q →
      Real.exp (-(q * Real.sqrt m)) * (barrierProbability m)^q ≤ barrierProbability (m*q)) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun n : ℕ =>
      Real.log (barrierProbability n) / n) atTop (𝓝 (-C)) := by
  have hp (n : ℕ) : 0 < barrierProbability n := by
    cases n with
    | zero => exact h1.trans_le (ha (by decide))
    | succ k =>
      have h := blocks 1 (k+1) (by decide) (by omega)
      simp only [one_mul] at h
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (pow_pos h1 _)) h
  let a : ℕ → ℝ := fun n => -Real.log (barrierProbability n)
  have hmono : Monotone a := fun m n h =>
    neg_le_neg (Real.log_le_log (hp n) (ha h))
  have lower (n : ℕ) : cost (3/2) * n ≤ a n := by
    have h := Real.log_le_log (hp n) (probability_upper n)
    rw [Real.log_exp] at h
    exact (action_linear n).trans (by dsimp [a]; linarith)
  have nn (n : ℕ) : 0 ≤ a n := (mul_nonneg cost_three_halves_pos.le (Nat.cast_nonneg _)).trans (lower n)
  have hblocks (m q : ℕ) (hm : 0 < m) (hq : 0 < q) :
      a (m*q) ≤ (q:ℝ) * (a m + Real.sqrt m) := by
    have hx := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos (hp m) q)) (blocks m q hm hq)
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (hp m) q).ne', Real.log_exp, Real.log_pow] at hx
    dsimp [a]
    linarith
  obtain ⟨C, hC, hl⟩ := block_cost_limit_positive a hmono nn hblocks cost_three_halves_pos (fun n _ => lower n)
  exact ⟨C, hC, by simpa [a, neg_div] using hl.neg⟩

end ExponentialBarrier

end

theorem OMA.solution : type_of% @OMA.S_mo_468731.main := by
  exact ExponentialBarrier.assemble ExponentialBarrier.probability_antitone
    ExponentialBarrier.barrier_one_pos
    (fun _ _ hm hq => ExponentialBarrier.block_probability_lower hm hq)
