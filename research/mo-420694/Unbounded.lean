import Mathlib

/-! The uniform-bound question of MathOverflow 420694. -/
noncomputable section
open Filter Set Real Topology

namespace DyadicOccupancy

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
local instance : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * π)))

def phase (j : ℕ) : Real.Angle := ((j : ℝ) : Real.Angle)

lemma returns (x : Real.Angle) : MapClusterPt x atTop phase := by
  let a : Real.Angle := ((1 : ℝ) : Real.Angle)
  have hd : DenseRange (fun j : ℤ => j • a) := by
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa [one_div] using (irrational_pi.natCast_mul (m := 2) (by decide)).inv
  have h := ((mapClusterPt_atTop_nsmul_tfae x a).out 0 3).mpr (hd x)
  change MapClusterPt x atTop (fun j : ℕ => ((j : ℝ) : Real.Angle))
  simpa [a,← Real.Angle.coe_nsmul,nsmul_eq_mul] using h

def weight (j : ℕ) (x : Real.Angle) : ℝ := 2^j * (x - phase j).sin ^ 2

lemma extend {U : Set Real.Angle} (ho : IsOpen U) (hu : U.Nonempty)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ j : ℕ, (U ∩ weight j ⁻¹' Set.Ioo a b).Nonempty := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨e,he,inside⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let c := (a+b)/2
  have hc : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  let d := fun j : ℕ => Real.arcsin (Real.sqrt (c/(2:ℝ)^j))
  have hsmall : Tendsto d atTop (𝓝 0) := by
    have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num))
    have hquot : Tendsto (fun j : ℕ => c/(2:ℝ)^j) atTop (𝓝 0) := by
      simpa [Function.comp_def,div_eq_mul_inv] using hinv.const_mul c
    simpa only [d,Function.comp_def,Real.sqrt_zero,Real.arcsin_zero] using Real.continuous_arcsin.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp hquot)
  have hsangle : Tendsto (fun j => ((d j : ℝ) : Real.Angle)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.Angle.coe_zero] using Real.Angle.continuous_coe.continuousAt.tendsto.comp hsmall
  have f1 := (returns x).frequently (Metric.ball_mem_nhds x (half_pos he))
  have f2 := hsangle (Metric.ball_mem_nhds 0 (half_pos he))
  obtain ⟨j,hj,hd⟩ := (f1.and_eventually f2).exists
  let y := phase j + ((d j : ℝ) : Real.Angle)
  have hy : y ∈ U := by
    apply inside
    change dist y x < e
    have hs : dist y (phase j) = dist ((d j : ℝ) : Real.Angle) 0 := by
      simp [y]
    have tr := dist_triangle y (phase j) x
    rw [hs] at tr
    change dist (phase j) x < e/2 at hj
    change dist ((d j : ℝ) : Real.Angle) 0 < e/2 at hd
    linarith
  have hq₀ : 0 ≤ c/(2:ℝ)^j := by positivity
  have hpow : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hq₁ : c/(2:ℝ)^j ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hw : weight j y = c := by
    have ht : (y - phase j) = ((d j : ℝ) : Real.Angle) := by dsimp [y]; abel
    rw [weight, ht, Real.Angle.sin_coe, show d j = _ from rfl, Real.sin_arcsin
      (by exact le_trans (by norm_num) (Real.sqrt_nonneg _))
      ((Real.sqrt_le_one).mpr hq₁), Real.sq_sqrt hq₀]
    field_simp
  refine ⟨j,y,hy,?_⟩
  change a < weight j y ∧ weight j y < b
  rw [hw]
  dsimp [c]
  constructor <;> linarith

lemma simultaneous (a b : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    (hb : ∀ i, b i < 1) (m : ℕ) :
    ∃ offsets : ℕ → ℕ, ∃ U : Set Real.Angle, IsOpen U ∧ U.Nonempty ∧
      ∀ i < m, ∀ x ∈ U, weight (offsets i) x ∈ Set.Ioo (a i) (b i) := by
  induction m with
  | zero => exact ⟨fun _ => 0,Set.univ,isOpen_univ,univ_nonempty,by omega⟩
  | succ m ih =>
    obtain ⟨f,U,ho,hu,all⟩ := ih
    obtain ⟨j,hj⟩ := extend ho hu (ha m) (hab m) (hb m)
    have cont : Continuous (weight j) := continuous_const.mul
      ((Real.Angle.continuous_sin.comp (continuous_id.sub continuous_const)).pow 2)
    refine ⟨Function.update f m j,U ∩ weight j ⁻¹' Set.Ioo (a m) (b m),
      ho.inter (cont.isOpen_preimage _ isOpen_Ioo),hj,?_⟩
    intro i hi x hx
    by_cases eq : i=m
    · subst i; simpa using hx.2
    · rw [Function.update_of_ne eq]
      exact all i (by omega) x hx.1

/-- For any m, one open dyadic interval contains at least m distinct terms with positive indices. -/
theorem unbounded (m : ℕ) :
    ∃ k : ℕ, 0 < k ∧ (m : ℕ∞) ≤
      ((Set.range (fun n : {n : ℕ // 0 < n} => Real.sin (n.val : ℝ)^2 / (2:ℝ)^n.val)) ∩
       Set.Ioo (1 / (2:ℝ)^(k+1)) (1 / (2:ℝ)^k)).encard := by
  let t : ℕ → ℝ := fun i => 1 - 1/((i:ℝ)+2)
  have tm : StrictMono t := by
    intro i j h
    have hij : (i:ℝ) < j := by exact_mod_cast h
    dsimp [t]
    have := one_div_lt_one_div_of_lt (show 0 < (i:ℝ)+2 by positivity) (by linarith : (i:ℝ)+2 < j+2)
    linarith
  have tlt (i : ℕ) : t i < 1 := by
    dsimp [t]
    exact sub_lt_self _ (by positivity)
  have tzero : t 0 = 1/2 := by norm_num [t]
  obtain ⟨f,U,ho,hu,all⟩ := simultaneous (fun i => t (2*i+1)) (fun i => t (2*i+2))
    (fun i => by have h := tm (show 0 < 2*i+1 by omega); rw [tzero] at h; linarith)
    (fun i => tm (by omega)) (fun i => tlt _) m
  obtain ⟨x,hx⟩ := hu
  let B := ∑ i : Fin m, (f i + 1)
  obtain ⟨k,hk,hB⟩ := ((returns x).frequently (ho.mem_nhds hx)).and_eventually
    (eventually_gt_atTop B) |>.exists
  have bound (i : Fin m) : f i < k := by
    have h : f i + 1 ≤ B := Finset.single_le_sum (f := fun j : Fin m => f j + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let v := fun i : Fin m => Real.sin ((k - f i : ℕ) : ℝ)^2 / (2:ℝ)^(k-f i)
  have scale (i : Fin m) : (2:ℝ)^k * v i = weight (f i) (phase k) := by
    have hi := bound i
    have hz : (phase k - phase (f i)).sin = Real.sin ((k - f i : ℕ) : ℝ) := by
      rw [phase,phase,← Real.Angle.coe_sub,Real.Angle.sin_coe,Nat.cast_sub (by omega)]
    have hs := pow_add (2:ℝ) (f i) (k-f i)
    rw [show f i + (k-f i) = k by omega] at hs
    rw [hs,weight,hz]
    dsimp [v]
    field_simp
  have pos : 0 < (2:ℝ)^k := by positivity
  have val (i : Fin m) := all i i.isLt (phase k) hk
  have inc : StrictMono v := by
    intro i j hij
    have h₁ := (val i).2
    have h₂ := (val j).1
    have h₃ := tm (show 2*i.val+2 < 2*j.val+1 by have : i.val < j.val := hij; omega)
    have h := h₁.trans (h₃.trans h₂)
    rw [← scale, ← scale] at h
    by_contra! hbad
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hbad pos.le)) h
  refine ⟨k,by omega,?_⟩
  have hc : (m : ℕ∞) ≤ (Set.range v).encard := by simpa using inc.injective.encard_range
  apply hc.trans (Set.encard_le_encard ?_)
  rintro _ ⟨i,rfl⟩
  refine ⟨⟨⟨k-f i,by have := bound i; omega⟩,rfl⟩,?_⟩
  have l := (val i).1
  have r := (val i).2
  rw [← scale] at l r
  have tl := tm (show 0 < 2*i.val+1 by omega)
  rw [tzero] at tl
  have tr := tlt (2*i.val+2)
  constructor
  · apply (div_lt_iff₀ (show (0:ℝ)<2^(k+1) by positivity)).2
    rw [pow_succ]
    nlinarith
  · apply (lt_div_iff₀ pos).2
    nlinarith

/-- No constant bounds the counts for the integer-indexed set and the closed intervals as posed. -/
theorem unbounded_integer_closed (m : ℕ) :
    ∃ k : ℤ, (m : ℕ∞) ≤
      ((Set.range (fun n : ℤ => Real.sin (n : ℝ)^2 / (2:ℝ)^n)) ∩
        Set.Icc (1 / (2:ℝ)^(k+1)) (1 / (2:ℝ)^k)).encard := by
  obtain ⟨k,_,hk⟩ := unbounded m
  refine ⟨k,hk.trans (Set.encard_le_encard ?_)⟩
  rintro y ⟨⟨n,rfl⟩,hl,hr⟩
  refine ⟨⟨(n.val : ℤ),by simp⟩,?_,?_⟩
  · simpa only [← Nat.cast_succ, zpow_natCast] using hl.le
  · simpa only [zpow_natCast] using hr.le

end DyadicOccupancy

#print axioms DyadicOccupancy.unbounded

#print axioms DyadicOccupancy.unbounded_integer_closed
