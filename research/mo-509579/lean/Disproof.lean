import OMAStatements.S_mo_509579

/-!
At ε = exp(-m), require the first k+2 interarrival times to lie in (ε/2,ε]
and their lifetimes in (0,ε/2]. Each arrival after the first then sees its
predecessor's death during the preceding ε time units. These arrivals all
occur before time mk, and the count exceeds the threshold k. The product law
assigns enough probability to these rectangles for the scaled logarithms to
stay above a fixed finite constant along these horizons.
-/

namespace ExpInterval

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- On the unit interval, the rate-one exponential density exceeds one third. -/
theorem expMeasure_Ioc_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ENNReal.ofReal ((b-a)/3) ≤ expMeasure 1 (Ioc a b) := by
  have hd (x : ℝ) (hx : x ∈ Ioc a b) : ENNReal.ofReal (1/3 : ℝ) ≤ exponentialPDF 1 x := by
    rw [exponentialPDF_of_nonneg (ha.trans hx.1.le), one_mul, one_mul]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr (hx.2.trans hb)).trans Real.exp_one_lt_three.le)
  change _ ≤ (volume.withDensity (exponentialPDF 1)) (Ioc a b)
  rw [withDensity_apply _ measurableSet_Ioc]
  calc
    _ = ∫⁻ _ in Ioc a b, ENNReal.ofReal (1/3 : ℝ) := by
      rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc hd

end ExpInterval

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Topology
open OMA.S_mo_509579

namespace PoissonBirthTail

def rectangle (ε : ℝ) : Set (ℝ × ℝ) := Ioc (ε/2) ε ×ˢ Ioc 0 (ε/2)

lemma cylinder_subset {ε : ℝ} (hε : ε ≤ 1) {k n : ℕ} (hn : k+2 ≤ n) :
    Set.pi (↑(Finset.range (k+2)) : Set ℕ) (fun _ => rectangle ε) ⊆
      {x | ∃ l : ℕ, (k : ℝ) < (prefixCount x n ε l : ℝ)} := by
  classical
  intro x hx
  have bounds (i : ℕ) (hi : i < k+2) :
      (ε/2 < (x i).1 ∧ (x i).1 ≤ ε) ∧ (0 < (x i).2 ∧ (x i).2 ≤ ε/2) :=
    hx i (Finset.mem_range.mpr hi)
  have time (i : ℕ) (hi : i < k+2) : birthTime x i ≤ n := by
    calc
      birthTime x i ≤ ∑ _j ∈ range (i+1), (1:ℝ) := Finset.sum_le_sum fun j hj =>
        (bounds j (by have h := Finset.mem_range.mp hj; omega)).1.2.trans hε
      _ = ((i+1 : ℕ) : ℝ) := by simp
      _ ≤ n := by exact_mod_cast (show i+1 ≤ n by omega)
  have count_le : k+1 ≤ prefixCount x n ε (k+2) := by
    unfold prefixCount
    calc
      k+1 = ((range (k+2)).erase 0).card := by
        rw [card_erase_of_mem (mem_range.mpr (by omega)), card_range]
        omega
      _ ≤ _ := by
        apply Finset.card_le_card
        intro i hi
        obtain ⟨hnz, his⟩ := mem_erase.mp hi
        have hir := mem_range.mp his
        refine mem_filter.mpr ⟨his, time i hir, ?_⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnz
        refine ⟨j, by omega, ?_, ?_⟩
        all_goals
          have ht : birthTime x (j+1) = birthTime x j + (x (j+1)).1 := by
            unfold birthTime
            rw [sum_range_succ]
          rw [ht]
          have h₁ := bounds j (by omega)
          have h₂ := bounds (j+1) hir
          linarith
  refine ⟨k+2, ?_⟩
  exact_mod_cast (show k < prefixCount x n ε (k+2) by omega)

lemma cylinder_mass (ε : ℝ) (l : ℕ) :
    streamLaw (Set.pi (↑(Finset.range l) : Set ℕ) (fun _ => rectangle ε)) =
    (((expMeasure 1).prod (expMeasure 1)) (rectangle ε)) ^ l := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hrect : MeasurableSet (rectangle ε) := measurableSet_Ioc.prod measurableSet_Ioc
  change (Measure.infinitePi (fun _ : ℕ => (expMeasure 1).prod (expMeasure 1))) _ = _
  rw [Measure.infinitePi_pi _ (s := Finset.range l) (t := fun _ : ℕ => rectangle ε)
    (fun _ _ => hrect)]
  simp

theorem cylinder_tail
    (scalar : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
        ENNReal.ofReal ((b-a)/3) ≤ expMeasure 1 (Ioc a b))
    (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    ENNReal.ofReal (Real.exp (-(12 : ℝ) * m * ((k : ℝ)+1))) ≤
    tailProbability (m*k) (Real.exp (-(m:ℝ)))
      (((m*k : ℕ) : ℝ)/Real.log (1/Real.exp (-(m:ℝ)))) := by
  let ε := Real.exp (-(m:ℝ))
  have ep : 0 < ε := Real.exp_pos _
  have e1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have th : ((m*k : ℕ) : ℝ)/Real.log (1/ε) = k := by
    simp only [ε, one_div, Real.log_inv, Real.log_exp, neg_neg, Nat.cast_mul]
    field_simp
  change _ ≤ tailProbability (m*k) ε (((m*k : ℕ) : ℝ)/Real.log (1/ε))
  rw [th]
  have hn : k+2 ≤ m*k := by have := Nat.mul_le_mul_right k hm; omega
  have escale : Real.exp (-3*(m:ℝ)) ≤ ε/6 := by
    have h6 : (6:ℝ) ≤ Real.exp (2*(m:ℝ)) := by
      have mm : (4:ℝ) ≤ m := by exact_mod_cast hm
      linarith [Real.add_one_le_exp (2*(m:ℝ))]
    have heq : Real.exp (-3*(m:ℝ)) * Real.exp (2*(m:ℝ)) = ε := by
      rw [← Real.exp_add]
      congr 1
      ring
    nlinarith only [mul_le_mul_of_nonneg_left h6 (Real.exp_pos (-3*(m:ℝ))).le, heq]
  have hgap := scalar (a:=ε/2) (b:=ε) (by positivity) (by linarith) e1
  have hmark := scalar (a:=0) (b:=ε/2) le_rfl (by positivity) (by linarith)
  have hfac₁ : ENNReal.ofReal (Real.exp (-3*(m:ℝ))) ≤ expMeasure 1 (Ioc (ε/2) ε) :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hgap
  have hfac₂ : ENNReal.ofReal (Real.exp (-3*(m:ℝ))) ≤ expMeasure 1 (Ioc 0 (ε/2)) :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hmark
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hrect : ENNReal.ofReal (Real.exp (-6*(m:ℝ))) ≤
      ((expMeasure 1).prod (expMeasure 1)) (rectangle ε) := by
    rw [rectangle, Measure.prod_prod]
    have heq : -6*(m:ℝ) = -3*m + -3*m := by ring
    rw [heq, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' hfac₁ hfac₂
  calc
    _ ≤ ENNReal.ofReal (Real.exp ((k+2 : ℕ)*(-6*(m:ℝ)))) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith only [mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) k)]
    _ = (ENNReal.ofReal (Real.exp (-6*(m:ℝ))))^(k+2) := by
      rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
    _ ≤ _ := (pow_le_pow_left' hrect (k+2)).trans <|
      (cylinder_mass ε (k+2)).symm.le.trans (measure_mono (cylinder_subset e1 hn))

end PoissonBirthTail

open Filter Set
open scoped Topology ENNReal

namespace PoissonBirthTail

/-- Exponentially likely rectangles on cofinal pairs of scales and horizons refute
the proposed superexponential estimate. The tail function contains its threshold. -/
theorem finite_lower_rate
    (P : ℝ → ℕ → ℝ≥0∞) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ m : ℕ, 4 ≤ m → ∀ k : ℕ, 2 ≤ k →
      ENNReal.ofReal (Real.exp (-C * m * ((k : ℝ) + 1))) ≤
        P (Real.exp (-(m : ℝ))) (m*k)) :
    (limsup (fun ε : ℝ => limsup (fun n : ℕ =>
      ENNReal.log (P ε n) / (n : EReal)) atTop) (𝓝[>] (0 : ℝ))) ≠ ⊥ := by
  let r : ℝ := -2*C
  have hi (m : ℕ) (hm : 4 ≤ m) :
      (r : EReal) ≤ limsup (fun n : ℕ =>
        ENNReal.log (P (Real.exp (-(m : ℝ))) n) / (n : EReal)) atTop := by
    apply le_limsup_of_frequently_le'
    rw [frequently_atTop]
    intro N
    let k := max 2 N
    have hk : 2 ≤ k := le_max_left _ _
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    refine ⟨m*k, (le_max_right 2 N).trans (Nat.le_mul_of_pos_left k (by omega)), ?_⟩
    have hlog := ENNReal.log_monotone (h m hm k hk)
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    have hmkn : (0 : EReal) ≤ ((m*k : ℕ) : EReal) := by positivity
    apply le_trans _ (EReal.div_le_div_right_of_nonneg hmkn hlog)
    rw [← EReal.coe_coe_eq_natCast, ← EReal.coe_div, EReal.coe_le_coe_iff, Nat.cast_mul]
    apply (le_div_iff₀ (mul_pos hm0 (by linarith : 0 < (k : ℝ)))).mpr
    dsimp [r]
    nlinarith [mul_nonneg (mul_nonneg hC hm0.le) (sub_nonneg.mpr hk1)]
  have hε : Tendsto (fun m : ℕ => Real.exp (-(m : ℝ))) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    · exact Eventually.of_forall (fun m => Real.exp_pos _)
  have low : (r : EReal) ≤ limsup (fun ε : ℝ => limsup (fun n : ℕ =>
      ENNReal.log (P ε n) / (n : EReal)) atTop) (𝓝[>] (0 : ℝ)) := by
    apply le_limsup_of_frequently_le'
    apply hε.frequently
    exact ((eventually_ge_atTop 4).mono (fun m hm => hi m hm)).frequently
  exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe r) low)

end PoissonBirthTail

open OMA.S_mo_509579

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509579.main) := by
  apply PoissonBirthTail.finite_lower_rate
    (fun ε n => tailProbability n ε ((n : ℝ) / Real.log (1 / ε))) 12 (by norm_num)
  apply PoissonBirthTail.cylinder_tail
  intro a b ha hab hb
  exact ExpInterval.expMeasure_Ioc_lower ha hab hb
