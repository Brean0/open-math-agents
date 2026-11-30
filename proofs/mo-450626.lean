import OMAStatements.S_mo_450626

-- Problem: https://lefttosolve.com/p/mo-450626
-- Credit: @Brean0


noncomputable section
namespace MO450626

def cdf (t : ℝ) : ℝ := 1 - Real.exp (-t)

def low (s h : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => max 0 (low s h i + h*cdf (s+low s h i) - h^2)

def high (s h : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => high s h i + h*cdf (s+high s h i+h) + h^2

lemma cdf_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cdf t := by
  unfold cdf
  have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  linarith

lemma cdf_mono : Monotone cdf := by
  intro x y h
  unfold cdf
  linarith [Real.exp_le_exp.mpr (neg_le_neg h)]

lemma cdf_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cdf y - cdf x ≤ y-x := by
  have h0 : 0 ≤ 1-Real.exp (-(y-x)) := cdf_nonneg (sub_nonneg.mpr hxy)
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have h2 := Real.add_one_le_exp (-(y-x))
  have h3 : Real.exp (-x) * (1-Real.exp (-(y-x))) ≤ 1-Real.exp (-(y-x)) :=
    mul_le_of_le_one_left h0 h1
  have e : Real.exp (-x) * Real.exp (-(y-x)) = Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp [cdf]
  nlinarith

lemma low_nonneg (s h : ℝ) (i : ℕ) : 0 ≤ low s h i := by
  cases i with
  | zero => rfl
  | succ i => exact le_max_left .. 

lemma high_nonneg (s h : ℝ) (hs : 0 ≤  s) (hh : 0 ≤  h) (i : ℕ) : 0 ≤ high s h i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [high]
    exact add_nonneg (add_nonneg ih (mul_nonneg hh (cdf_nonneg (by linarith)))) (sq_nonneg h)

lemma low_le_high (s h : ℝ) (hs : 0 ≤  s) (hh : 0 ≤  h) (i : ℕ) : low s h i ≤ high s h i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    apply max_le (high_nonneg s h hs hh (i+1))
    rw [high]
    have t : s+low s h i ≤ s+high s h i+h := by linarith
    linarith [mul_le_mul_of_nonneg_left (cdf_mono t) hh, sq_nonneg h]

private theorem iter_width (s h : ℝ) (hs : 0 ≤  s) (hh : 0 ≤  h) (i : ℕ) :
    high s h i - low s h i ≤ 3*h*((1+h)^i-1) := by
  induction i with
  | zero => simp [high,low]
  | succ i ih =>
    have le := low_le_high s h hs hh i
    have hn := low_nonneg s h i
    have hd := cdf_lipschitz (x:=s+low s h i) (y:=s+high s h i+h) (by linarith) (by linarith)
    have bound := mul_le_mul_of_nonneg_left hd hh
    have prev := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1+h)
    rw [high,low,pow_succ (1+h) i]
    nlinarith only [show low s h i + h*cdf (s+low s h i)-h^2 ≤ max 0 _ from le_max_right ..,
      bound, prev]

theorem euler_width (s : ℝ) (hs : 0 ≤  s) (K : ℕ) (hK : 0 < K) :
    high s (1/(K:ℝ)) K - low s (1/(K:ℝ)) K ≤ 3*Real.exp 1/K := by
  let h := 1/(K:ℝ)
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  have hh : 0 ≤  h := by dsimp [h]; positivity
  have base : 1+h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
  have pe := pow_le_pow_left₀ (by linarith : 0 ≤ 1+h) base K
  have he : (Real.exp h)^K = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [h]
    field_simp
  rw [he] at pe
  have res := iter_width s h hs hh K
  calc
    high s h K-low s h K ≤ 3*h*((1+h)^K-1) := res
    _ ≤ 3*h*Real.exp 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by dsimp [h]; ring
end MO450626


noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset Topology

namespace MO450626

def hit (x t : ℝ) : ℝ := if x ≤ t then 1 else 0

def total (x : ℕ → ℝ) (t : ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, hit (x i) t

lemma strong_counts {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (meas : ∀ k, Measurable (X k)) (ind : iIndepFun X μ)
    (ident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (tail : ∀ k (t : ℝ), 0≤t → (μ {ω | t < X k ω}).toReal = Real.exp (-t))
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => total (fun i => X i ω) t n / n) atTop
      (𝓝 (1-Real.exp (-t))) := by
  let g := fun x : ℝ => hit x t
  have hg : Measurable g := by
    exact measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const
  let A := {ω | X 0 ω ≤ t}
  have hA : MeasurableSet A := measurableSet_le (meas 0) measurable_const
  have hfunc : (fun ω => g (X 0 ω)) = A.indicator (fun _ => (1:ℝ)) := by
    funext ω; simp [A,g,hit,Set.indicator_apply]
  have hInt : Integrable (fun ω => g (X 0 ω)) μ := by
    rw [hfunc]
    exact (integrable_const _).indicator hA
  have hmean : ∫ ω, g (X 0 ω) ∂μ = 1-Real.exp (-t) := by
    rw [hfunc,integral_indicator_const _ hA]
    have neg : Aᶜ = {ω | t < X 0 ω} := by ext ω; simp [A]
    have htail := tail 0 t ht
    change μ.real {ω | t < X 0 ω} = _ at htail
    rw [← neg,measureReal_compl hA] at htail
    simpa using (show μ.real A = 1 - Real.exp (-t) by simpa using (eq_sub_iff_add_eq.mpr (by linarith [htail,show μ.real Set.univ = 1 by simp])))
  have law := strong_law_ae_real (μ := μ) (fun i ω => g (X i ω)) hInt
    (fun _ _ h => (ind.indepFun h).comp hg hg) (fun i => (ident i).comp hg)
  rwa [hmean] at law

lemma divK (K : ℕ) (hK : 0<K) :
    Tendsto (fun n : ℕ => ((n/K:ℕ):ℝ)/n) atTop (𝓝 (1/(K:ℝ))) := by
  have h1 : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hKr : (0:ℝ)<K := by exact_mod_cast hK
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => 1/(K:ℝ)-1/(n:ℝ))
    (h := fun _ : ℕ => 1/(K:ℝ))
  · simpa using (tendsto_const_nhds (x := 1/(K:ℝ))).sub h1
  · exact tendsto_const_nhds
  · filter_upwards [hn] with n hn
    have h : n < (n/K+1)*K := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n hK
    have h' : (n:ℝ) < (((n/K:ℕ):ℝ)+1)*K := by exact_mod_cast h
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    field_simp
    nlinarith
  · filter_upwards [hn] with n hn
    have h : (n/K)*K ≤ n := Nat.div_mul_le_self _ _
    have h' : ((n/K:ℕ):ℝ)*K ≤ n := by exact_mod_cast h
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    exact (div_le_div_iff₀ hn' hKr).mpr (by linarith)

lemma prefix_count {x : ℕ → ℝ} {t p : ℝ} (law : Tendsto (fun m : ℕ => total x t m / m) atTop (𝓝 p))
    (K : ℕ) (hK : 0<K) (i : ℕ) :
    Tendsto (fun n : ℕ => total x t (i*(n/K)) / n) atTop (𝓝 ((i:ℝ)/K*p)) := by
  rcases i with _ | i
  · simp [total]
  have pos : 0 < i+1 := by omega
  have top : Tendsto (fun n : ℕ => (i+1)*(n/K)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => n/K)
    · intro n; exact Nat.le_mul_of_pos_left _ pos
    · exact Nat.tendsto_div_const_atTop hK.ne'
  have hp := law.comp top
  have ratio := (divK K hK).const_mul ((i+1:ℕ):ℝ)
  have prod := hp.mul ratio
  have hn : ∀ᶠ n : ℕ in atTop, K ≤ n := eventually_ge_atTop K
  have eqn : (fun n : ℕ => total x t ((i+1)*(n/K))/((i+1)*(n/K):ℕ) *
      (((i+1:ℕ):ℝ)*(((n/K:ℕ):ℝ)/n))) =ᶠ[atTop]
      (fun n : ℕ => total x t ((i+1)*(n/K))/n) := by
    filter_upwards [hn] with n hn
    have hdiv : 0 < n/K := Nat.div_pos hn hK
    push_cast
    field_simp
  apply Filter.Tendsto.congr' eqn
  simpa only [Function.comp_apply,div_eq_mul_inv,one_mul,mul_one,mul_comm,mul_left_comm,mul_assoc] using prod

lemma block {x : ℕ → ℝ} {t p : ℝ} (law : Tendsto (fun m : ℕ => total x t m / m) atTop (𝓝 p))
    (K : ℕ) (hK : 0<K) (i : ℕ) :
    Tendsto (fun n : ℕ => (total x t ((i+1)*(n/K))-total x t (i*(n/K)))/n)
      atTop (𝓝 ((1/(K:ℝ))*p)) := by
  have H := (prefix_count law K hK (i+1)).sub (prefix_count law K hK i)
  convert H using 1
  · funext n; ring
  · push_cast; ring

end MO450626


open Filter MeasureTheory ProbabilityTheory Set Finset Topology
open OMA.S_mo_450626

namespace MO450626

variable {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)

lemma score_step (k : ℕ) :
    score X s n ω (k+1) = score X s n ω k +
      hit (X k ω) (s+score X s n ω k) / n := by
  change score X s n ω k + (if X k ω ≤ s+score X s n ω k then 1/(n:ℝ) else 0) = _
  by_cases h : X k ω ≤ s+score X s n ω k <;> simp [hit,h]

lemma score_increment (start length : ℕ) :
    0 ≤ score X s n ω (start+length) - score X s n ω start ∧
    score X s n ω (start+length) - score X s n ω start ≤ (length:ℝ)/n := by
  induction length with
  | zero => simp
  | succ l ih =>
    rw [show start+(l+1)=start+l+1 by omega,score_step]
    have h0 : 0 ≤ hit (X (start+l) ω) (s+score X s n ω (start+l)) := by unfold hit; split <;> norm_num
    have h1 : hit (X (start+l) ω) (s+score X s n ω (start+l)) ≤ 1 := by unfold hit; split <;> norm_num
    have v := div_nonneg h0 (Nat.cast_nonneg n)
    have w := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)
    rw [Nat.cast_succ,add_div]
    constructor <;> linarith [ih.1,ih.2]

lemma total_step (x : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    total x t (k+1) = total x t k + hit (x k) t := by simp [total,Finset.sum_range_succ]

lemma hit_mono (x : ℝ) : Monotone (hit x) := by
  intro a b hab
  unfold hit
  split <;> split <;> simp_all <;> linarith

lemma score_compare (start length : ℕ) (l u : ℝ)
    (hl : l ≤ score X s n ω start) (hu : score X s n ω start + length/n ≤ u) :
    let x := fun i => X i ω
    let f := score X s n ω
    (total x (s+l) (start+length) - total x (s+l) start)/n ≤ f (start+length)-f start ∧
      f (start+length)-f start ≤ (total x (s+u) (start+length)-total x (s+u) start)/n := by
  dsimp only
  induction length with
  | zero => simp
  | succ d ih =>
    have hdn : (d:ℝ)/n ≤ (d+1:ℕ)/n := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      exact_mod_cast Nat.le_succ d
    have prev := ih (by linarith)
    have diff := score_increment X s n ω start d
    have left := div_le_div_of_nonneg_right
      (hit_mono (X (start+d) ω) (show s+l ≤ s+score X s n ω (start+d) by linarith [diff.1]))
      (Nat.cast_nonneg n)
    have right := div_le_div_of_nonneg_right
      (hit_mono (X (start+d) ω) (show s+score X s n ω (start+d) ≤ s+u by linarith [diff.2]))
      (Nat.cast_nonneg n)
    rw [show start+(d+1)=start+d+1 by omega,score_step,total_step,total_step]
    simp only [sub_div,add_div] at prev ⊢
    constructor <;> linarith [prev.1,prev.2]
end MO450626


noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset Topology
open OMA.S_mo_450626

namespace MO450626

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (meas : ∀ k, Measurable (X k)) (ind : iIndepFun X μ)
    (ident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (tail : ∀ k (t : ℝ), 0 ≤ t → (μ {ω | t < X k ω}).toReal = Real.exp (-t))
    (s : ℝ) (hs : 0 ≤ s)

include μ X meas ind ident tail hs in
lemma sandwich (K : ℕ) (hK : 0 < K) :
    let h := 1/(K:ℝ)
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
       low s h K ≤ score X s n ω n ∧ score X s n ω n ≤ high s h K + h^2 := by
  let h := 1/(K:ℝ)
  have hKr : 0 < (K:ℝ) := by exact_mod_cast hK
  have hh : 0 < h := by dsimp [h]; positivity
  have he : 0 < h^2 := by positivity
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have eval (i : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      low s h i ≤ score X s n ω (i*(n/K)) ∧ score X s n ω (i*(n/K)) ≤ high s h i := by
    induction i with
    | zero => simp [low,high,score]
    | succ i prev =>
      have hL := strong_counts μ X meas ind ident tail (s+low s h i) (by linarith [low_nonneg s h i])
      have hU := strong_counts μ X meas ind ident tail (s+(high s h i+h))
        (by linarith [high_nonneg s h hs hh.le i])
      filter_upwards [prev,hL,hU] with ω hprev lawL lawU
      have L := block lawL K hK i
      have U := block lawU K hK i
      have L' := L.eventually_const_lt (show h*cdf (s+low s h i)-h^2 < _ by
        change h*cdf (s+low s h i)-h^2 < h*cdf (s+low s h i); linarith)
      have U' := U.eventually_lt_const (show _ < h*cdf (s+(high s h i+h))+h^2 by
        change h*cdf (s+(high s h i+h)) < h*cdf (s+(high s h i+h))+h^2; linarith)
      filter_upwards [hprev,L',U',hn] with n hp hlow hhigh hn
      have hr : ((n/K:ℕ):ℝ)/n ≤ h := by
        have hn' : (0:ℝ)<n := by exact_mod_cast hn
        have hmul := Nat.div_mul_le_self n K
        exact (div_le_div_iff₀ hn' hKr).2 (by simpa using (show ((n/K:ℕ):ℝ)*K ≤ n by exact_mod_cast hmul))
      have cp := score_compare X s n ω (i*(n/K)) (n/K) (low s h i) (high s h i+h)
        hp.1 (by linarith [hp.2])
      have hnext : i*(n/K)+n/K = (i+1)*(n/K) := by ring
      dsimp only at cp
      rw [hnext] at cp
      have positive := (score_increment X s n ω 0 ((i+1)*(n/K))).1
      simp only [Nat.zero_add] at positive
      constructor
      · change max 0 (low s h i+h*cdf (s+low s h i)-h^2) ≤ _
        apply max_le
        · simpa [score] using positive
        · linarith [cp.1,hp.1]
      · change _ ≤ high s h i + h*cdf (s+high s h i+h)+h^2
        rw [add_assoc s]
        linarith [cp.2,hp.2]
  have small : Tendsto (fun n : ℕ => (K:ℝ)/n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (K:ℝ)
  filter_upwards [eval K] with ω e
  filter_upwards [e,small.eventually_lt_const he,hn] with n hmid hsmall hn
  have eqn : K*(n/K) + n%K = n := by simpa [Nat.add_comm] using Nat.mod_add_div n K
  have increment := score_increment X s n ω (K*(n/K)) (n%K)
  rw [eqn] at increment
  have hrem : ((n%K:ℕ):ℝ)/n ≤ (K:ℝ)/n := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact_mod_cast (Nat.mod_lt n hK).le
  constructor <;> linarith [hmid.1,hmid.2,increment.1,increment.2]

end MO450626

open MO450626
theorem OMA.solution : type_of% @OMA.S_mo_450626.main := by
  intro Ω mΩ μ pμ X meas ind ident tail s hs
  have all : ∀ᵐ ω ∂μ, ∀ K : ℕ, 0 < K → ∀ᶠ n : ℕ in atTop,
      low s (1/(K:ℝ)) K ≤ score X s n ω n ∧
      score X s n ω n ≤ high s (1/(K:ℝ)) K + (1/(K:ℝ))^2 := by
    apply ae_all_iff.mpr
    intro K
    by_cases hK : 0 < K
    · filter_upwards [sandwich μ X meas ind ident tail s hs K hK] with ω h using fun _ => h
    · exact ae_of_all _ (by simp [hK])
  filter_upwards [all] with ω bounds
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  have hz : Tendsto (fun K : ℕ => 3*Real.exp 1/(K:ℝ) + (1/(K:ℝ))^2) atTop (𝓝 0) := by
    have base : Tendsto (fun K : ℕ => (1:ℝ)/K) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv] using (base.const_mul (3*Real.exp 1)).add (base.pow 2)
  obtain ⟨K,hK,hε⟩ := ((eventually_gt_atTop 0).and (hz.eventually_lt_const he)).exists
  have hw := euler_width s hs K hK
  obtain ⟨N,hN⟩ := eventually_atTop.mp (bounds K hK)
  refine ⟨N,?_⟩
  intro m hm n hn
  have h₁ := hN m hm
  have h₂ := hN n hn
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

