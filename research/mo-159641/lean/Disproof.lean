import OMAStatements.S_mo_159641

/-!
A stationary marked Poisson characteristic functional can involve every derivative order.
The order marks have geometric probabilities. For each proposed finite order N, a single
mark of order N+1 forces the modulus to stay below one along compactly supported
oscillating tests whose lower jets converge uniformly to zero.
-/

section

open Filter MeasureTheory Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace GelfandJet

variable {k : ℕ} {α : Type*} [MeasurableSpace α]

private theorem entrywise_exp_pos {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosSemidef) :
    (Matrix.of fun i j => Complex.exp (A i j)).PosSemidef := by
  classical
  let power (n : ℕ) := Matrix.of fun i j => (A i j) ^ n
  have hpower (n : ℕ) : (power n).PosSemidef := by
    induction n with
    | zero =>
      simpa [power, Matrix.vecMulVec] using
        Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin k => (1 : ℂ))
    | succ n ih =>
      simpa [power, pow_succ, Matrix.hadamard] using ih.hadamard hA
  let term (n : ℕ) := (n.factorial : ℂ)⁻¹ • power n
  have hterm (n : ℕ) : (term n).PosSemidef :=
    (hpower n).smul (show (0 : ℂ) ≤ (n.factorial : ℂ)⁻¹ by positivity)
  have hsum (N : ℕ) : 0 ≤ ∑ n ∈ Finset.range N, term n :=
    Finset.sum_nonneg fun n _ => (hterm n).nonneg
  apply Matrix.nonneg_iff_posSemidef.mp
  apply ge_of_tendsto' (x := atTop) _ hsum
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa [term, power, Matrix.sum_apply, div_eq_mul_inv, mul_comm, Complex.exp_eq_exp_ℂ] using
    (NormedSpace.expSeries_div_hasSum_exp (A i j)).tendsto_sum_nat

private theorem integral_kernel_pos (μ : Measure α)
    (A : α → Matrix (Fin k) (Fin k) ℂ)
    (hA : ∀ t, (A t).PosSemidef)
    (hi : ∀ i j, Integrable (fun t => A t i j) μ) :
    (Matrix.of fun i j => ∫ t, A t i j ∂μ).PosSemidef := by
  classical
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simpa [Matrix.conjTranspose_apply, ← integral_conj] using
      integral_congr_ae (μ := μ) (ae_of_all _ (fun t => (hA t).isHermitian.apply i j))
  · intro c
    have hpos (t : α) := (hA t).dotProduct_mulVec_nonneg c
    have h (t : α) : 0 ≤ ∑ i, ∑ j, star (c i) * (A t i j * c j) := by
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum] using hpos t
    have hI := integral_nonneg (μ := μ) h
    have inner (i j : Fin k) : Integrable (fun t => star (c i) * (A t i j * c j)) μ :=
      ((hi i j).mul_const _).const_mul _
    rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => inner i j))] at hI
    simp_rw [integral_finsetSum Finset.univ (fun j _ => inner _ j), integral_const_mul, integral_mul_const] at hI
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum] using hI

/-- The characteristic matrix of compound Poisson real jump evaluations is positive semidefinite. -/
theorem compoundPoisson_posSemidef (μ : Measure α) [IsFiniteMeasure μ]
    (v : Fin k → α → ℝ) (hv : ∀ i, Measurable (v i)) :
    (Matrix.of fun i j => Complex.exp (∫ t,
      Complex.exp (((v i t - v j t : ℝ) : ℂ) * Complex.I) - 1 ∂μ)).PosSemidef := by
  classical
  let A (t : α) := Matrix.of fun i j => Complex.exp (((v i t - v j t : ℝ) : ℂ) * Complex.I)
  have hA (t : α) : (A t).PosSemidef := by
    let z (i : Fin k) := Complex.exp ((v i t : ℂ) * Complex.I)
    convert Matrix.posSemidef_vecMulVec_self_star z using 1
    ext i j
    simp [A, z, Matrix.vecMulVec_apply, Complex.exp_sub, sub_mul,
      ← Complex.exp_conj, Complex.exp_neg, div_eq_mul_inv]
  have hi (i j : Fin k) : Integrable (fun t => A t i j) μ := by
    apply Integrable.of_bound (C := 1)
    · change AEStronglyMeasurable (fun t => Complex.exp (((v i t - v j t : ℝ) : ℂ) * Complex.I)) μ
      exact (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp ((hv i).sub (hv j))).mul_const _)).aestronglyMeasurable
    · exact ae_of_all _ fun t => (Complex.norm_exp_ofReal_mul_I _).le
  have hB := entrywise_exp_pos (integral_kernel_pos μ A hA hi)
  have h := hB.smul (Real.exp_pos (-(μ.real Set.univ))).le
  convert h using 1
  ext i j
  change Complex.exp (∫ t, A t i j - 1 ∂μ) = Real.exp (-μ.real Set.univ) •
    Complex.exp (∫ t, A t i j ∂μ)
  rw [integral_sub (hi i j) (integrable_const 1), Complex.exp_sub]
  simp [div_eq_mul_inv, Complex.real_smul, Complex.ofReal_exp, Complex.exp_neg, mul_comm]

/-- An infinite intensity is allowed when a simultaneous finite-measure window contains all
the nonzero evaluations in the chosen finite family. -/
theorem compoundPoisson_posSemidef_of_window (μ : Measure α)
    (v : Fin k → α → ℝ) (hv : ∀ i, Measurable (v i))
    (s : Set α) (hs : μ s ≠ ⊤) (hz : ∀ i t, t ∉ s → v i t = 0) :
    (Matrix.of fun i j => Complex.exp (∫ t,
      Complex.exp (((v i t - v j t : ℝ) : ℂ) * Complex.I) - 1 ∂μ)).PosSemidef := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hs
  convert compoundPoisson_posSemidef (μ.restrict s) v hv using 1
  ext i j
  simp only [Matrix.of_apply]
  congr 1
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
    by simp [hz i t ht, hz j t ht]).symm

/-- Countably many independent jump types can instead be combined by summing their
characteristic exponents, whenever those scalar series converge. -/
theorem exp_tsum_posSemidef (B : ℕ → Fin k → Fin k → ℂ)
    (hB : ∀ n, (Matrix.of fun i j => Complex.exp (B n i j)).PosSemidef)
    (hS : ∀ i j, Summable fun n => B n i j) :
    (Matrix.of fun i j => Complex.exp (∑' n, B n i j)).PosSemidef := by
  classical
  let M (N : ℕ) := Matrix.of fun i j => Complex.exp (∑ n ∈ Finset.range N, B n i j)
  have hM (N : ℕ) : (M N).PosSemidef := by
    induction N with
    | zero =>
      simpa [M, Matrix.vecMulVec] using
        Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin k => (1 : ℂ))
    | succ N ih =>
      simpa [M, Finset.sum_range_succ, Complex.exp_add, Matrix.hadamard] using ih.hadamard (hB N)
  apply Matrix.nonneg_iff_posSemidef.mp
  apply ge_of_tendsto' (x := atTop) _ (fun N => (hM N).nonneg)
  exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j =>
    Complex.continuous_exp.continuousAt.tendsto.comp (hS i j).hasSum.tendsto_sum_nat))

open scoped Distributions

/-- Exponent for translation-invariant Poisson points carrying a derivative-order mark. -/
noncomputable def markedExponent (p : ℕ → ℝ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) : ℂ :=
  ∑' n, (p n : ℂ) * ∫ t : ℝ, Complex.exp
    (Complex.ofReal (iteratedDeriv n (φ : ℝ → ℝ) t) * Complex.I) - 1

/-- Positivity on the actual test space for all nonnegative summable mark intensities. -/
theorem markedExponent_posSemidef (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (φ : Fin k → 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    (Matrix.of fun i j => Complex.exp (markedExponent p (φ i - φ j))).PosSemidef := by
  classical
  let s := ⋃ i, tsupport (φ i : ℝ → ℝ)
  have hs : volume s < ⊤ := (isCompact_iUnion (fun i => (φ i).hasCompactSupport)).measure_lt_top
  let v n i := iteratedDeriv n (φ i : ℝ → ℝ)
  have order (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top)
  have hv (n : ℕ) (i : Fin k) : Continuous (v n i) :=
    (φ i).contDiff.continuous_iteratedDeriv _ (order n)
  have hz (n : ℕ) (i : Fin k) (t : ℝ) (ht : t ∉ s) : v n i t = 0 := by
    have hi : t ∉ tsupport (φ i : ℝ → ℝ) := fun h => ht (Set.mem_iUnion.mpr ⟨i,h⟩)
    have he := (notMem_tsupport_iff_eventuallyEq.mp hi).iteratedDeriv_eq n
    simpa [v] using he
  let u n i j t := Complex.exp (((v n i t - v n j t : ℝ) : ℂ) * Complex.I) - 1
  let B (n : ℕ) (i j : Fin k) := (p n : ℂ) * ∫ t : ℝ, u n i j t
  have hB (n : ℕ) : (Matrix.of fun i j => Complex.exp (B n i j)).PosSemidef := by
    let c := ENNReal.ofReal (p n)
    have hsc : (c • volume) s ≠ ⊤ := by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs.ne
    have H := compoundPoisson_posSemidef_of_window (c • volume) (v n)
      (fun i => (hv n i).measurable) s hsc (hz n)
    simpa [B, u, c, ENNReal.toReal_ofReal (hp n), Complex.real_smul] using H
  have hS (i j : Fin k) : Summable fun n => B n i j := by
    apply (hsum.mul_right (2 * volume.real s)).of_norm_bounded
    intro n
    have he : ∫ t in s, u n i j t = ∫ t, u n i j t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
        by simp [u, hz n i t ht, hz n j t ht]
    have hb : ‖∫ t in s, u n i j t‖ ≤ 2 * volume.real s :=
      norm_setIntegral_le_of_norm_le_const hs (fun t _ => by
        simpa only [u, Complex.norm_exp_ofReal_mul_I, norm_one, one_add_one_eq_two] using
          norm_sub_le (Complex.exp (((v n i t - v n j t : ℝ) : ℂ) * Complex.I)) 1)
    simpa [B, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp n), he] using
      mul_le_mul_of_nonneg_left hb (hp n)
  convert exp_tsum_posSemidef B hB hS using 1
  ext i j
  have hc (n : ℕ) (l : Fin k) (t : ℝ) : ContDiffAt ℝ n (φ l : ℝ → ℝ) t :=
    ((φ l).contDiff.of_le (order n)).contDiffAt
  change Complex.exp (∑' n, (p n : ℂ) * ∫ t : ℝ, Complex.exp
    (Complex.ofReal (iteratedDeriv n ((φ i : ℝ → ℝ) - (φ j : ℝ → ℝ)) t) * Complex.I) - 1) = _
  simp only [iteratedDeriv_sub (hc _ i _) (hc _ j _)]
  rfl


end GelfandJet

end

section

open Filter MeasureTheory Set OMA.S_mo_159641
open scoped Topology

namespace GelfandJet

/-- Contribution at location t from a jump of derivative order n. -/
noncomputable def jumpIntegrand (n : ℕ) (φ : Test) (t : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (iteratedDeriv n (φ : ℝ → ℝ) t) * Complex.I) - 1

private theorem test_smooth (n : ℕ) (φ : Test) : ContDiff ℝ n (φ : ℝ → ℝ) :=
  φ.contDiff.of_le (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top))

theorem jet_zero_off_support (n : ℕ) (φ : Test) {t : ℝ} (ht : t ∉ tsupport (φ : ℝ → ℝ)) :
    iteratedDeriv n (φ : ℝ → ℝ) t = 0 := by
  simpa using (notMem_tsupport_iff_eventuallyEq.mp ht).iteratedDeriv_eq n

theorem jumpIntegrand_zero_off_support (n : ℕ) (φ : Test) {t : ℝ}
    (ht : t ∉ tsupport (φ : ℝ → ℝ)) : jumpIntegrand n φ t = 0 := by
  simp [jumpIntegrand, jet_zero_off_support n φ ht]

theorem jumpIntegrand_continuous (n : ℕ) (φ : Test) : Continuous (jumpIntegrand n φ) :=
  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    ((test_smooth n φ).continuous_iteratedDeriv' n)).mul continuous_const)).sub continuous_const

theorem jumpIntegrand_integrable (n : ℕ) (φ : Test) : Integrable (jumpIntegrand n φ) := by
  apply (jumpIntegrand_continuous n φ).integrable_of_hasCompactSupport
  apply φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro t ht
  by_contra h
  exact ht (jumpIntegrand_zero_off_support n φ h)

theorem jumpIntegrand_re_integrable (n : ℕ) (φ : Test) :
    Integrable (fun t => (jumpIntegrand n φ t).re) :=
  (jumpIntegrand_integrable n φ).re

theorem jumpIntegrand_norm_le_two (n : ℕ) (φ : Test) (t : ℝ) : ‖jumpIntegrand n φ t‖ ≤ 2 := by
  simpa only [jumpIntegrand, Complex.norm_exp_ofReal_mul_I, norm_one, one_add_one_eq_two]
    using norm_sub_le (Complex.exp (Complex.ofReal (iteratedDeriv n (φ : ℝ → ℝ) t) * Complex.I)) 1

theorem norm_integral_jumpIntegrand_le (n : ℕ) (φ : Test) :
    ‖∫ t, jumpIntegrand n φ t‖ ≤ 2 * volume.real (tsupport (φ : ℝ → ℝ)) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := tsupport (φ : ℝ → ℝ)) (fun t ht => jumpIntegrand_zero_off_support n φ ht)]
  exact norm_setIntegral_le_of_norm_le_const φ.hasCompactSupport.measure_lt_top
    (fun t _ => jumpIntegrand_norm_le_two n φ t)

theorem jumpTerms_summable (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hsum : Summable p) (φ : Test) :
    Summable (fun n => (p n : ℂ) * ∫ t, jumpIntegrand n φ t) := by
  apply (hsum.mul_right (2 * volume.real (tsupport (φ : ℝ → ℝ)))).of_norm_bounded
  intro n
  simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp n)] using
    mul_le_mul_of_nonneg_left (norm_integral_jumpIntegrand_le n φ) (hp n)

theorem markedExponent_zero (p : ℕ → ℝ) : markedExponent p 0 = 0 := by
  simp [markedExponent]

theorem exp_markedExponent_normalized (p : ℕ → ℝ) :
    Complex.exp (markedExponent p 0) = 1 := by simp [markedExponent_zero]

theorem exp_markedExponent_stationary (p : ℕ → ℝ) :
    Stationary (fun φ => Complex.exp (markedExponent p φ)) := by
  intro a φ ψ hψ
  have hshift (n : ℕ) (t : ℝ) : jumpIntegrand n ψ t = jumpIntegrand n φ (t - a) := by
    simp only [jumpIntegrand, show (ψ : ℝ → ℝ) = fun x => φ (x - a) from funext hψ,
      iteratedDeriv_comp_sub_const]
  apply congrArg Complex.exp
  unfold markedExponent
  apply tsum_congr
  intro n
  change _ * (∫ t, jumpIntegrand n ψ t) = _ * (∫ t, jumpIntegrand n φ t)
  simp only [hshift, integral_sub_right_eq_self]

theorem jumpIntegrand_add_of_disjoint (n : ℕ) (φ ψ : Test)
    (h : Disjoint (tsupport (φ : ℝ → ℝ)) (tsupport (ψ : ℝ → ℝ))) (t : ℝ) :
    jumpIntegrand n (φ + ψ) t = jumpIntegrand n φ t + jumpIntegrand n ψ t := by
  have he : iteratedDeriv n ((φ + ψ : Test) : ℝ → ℝ) t =
      iteratedDeriv n (φ : ℝ → ℝ) t + iteratedDeriv n (ψ : ℝ → ℝ) t :=
    iteratedDeriv_add (test_smooth n φ).contDiffAt (test_smooth n ψ).contDiffAt
  by_cases ht : t ∈ tsupport (φ : ℝ → ℝ)
  · have hψ : t ∉ tsupport (ψ : ℝ → ℝ) := fun hψ => Set.disjoint_left.mp h ht hψ
    simp only [jumpIntegrand, he]
    simp [jet_zero_off_support n ψ hψ]
  · simp only [jumpIntegrand, he]
    simp [jet_zero_off_support n φ ht]

theorem exp_markedExponent_independentValues (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hsum : Summable p) : IndependentValues (fun φ => Complex.exp (markedExponent p φ)) := by
  intro φ ψ h
  change Complex.exp (markedExponent p (φ + ψ)) = Complex.exp (markedExponent p φ) * Complex.exp (markedExponent p ψ)
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  change (∑' n, (p n : ℂ) * ∫ t, jumpIntegrand n (φ + ψ) t) = _ + _
  simp_rw [jumpIntegrand_add_of_disjoint _ _ _ h,
    integral_add (jumpIntegrand_integrable _ φ) (jumpIntegrand_integrable _ ψ), mul_add]
  exact (jumpTerms_summable p hp hsum φ).tsum_add (jumpTerms_summable p hp hsum ψ)


end GelfandJet

end

section

open Filter Set TopologicalSpace OMA.S_mo_159641
open scoped Distributions Topology

namespace GelfandJet

/-- A separate copy permits the norm defined by q and the original LF topology to coexist. -/
private def GaugeSpace (_q : Seminorm ℝ Test) := Test

private noncomputable instance (q : Seminorm ℝ Test) : SeminormedAddCommGroup (GaugeSpace q) :=
  q.toAddGroupSeminorm.toSeminormedAddCommGroup

private noncomputable instance (q : Seminorm ℝ Test) : NormedSpace ℝ (GaugeSpace q) where
  toModule := inferInstanceAs (Module ℝ Test)
  norm_smul_le a f := (map_smul_eq_mul q a f).le

/-- A seminorm on the test space is continuous if its restriction to each fixed compact
support is continuous. The linear universal property applies to the identity into the
space carrying the given seminorm. -/
theorem continuous_seminorm_of_fixed_compacts (q : Seminorm ℝ Test)
    (hq : ∀ K : Compacts ℝ, Continuous fun φ : 𝓓_{K}(ℝ, ℝ) =>
      q (TestFunction.ofSupportedIn (Ω := (⊤ : Opens ℝ)) (Set.subset_univ _) φ)) :
    Continuous q := by
  let toGauge : Test →ₗ[ℝ] GaugeSpace q := LinearMap.id
  have h : Continuous toGauge := by
    apply (TestFunction.continuous_iff_continuous_comp toGauge).mpr
    intro K hK
    let g := toGauge.comp (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
    change Continuous g
    apply continuous_of_continuousAt_zero g
    change Tendsto g (𝓝 0) (𝓝 (g 0))
    rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hzero := (hq K).continuousAt (x := 0)
    change Tendsto (fun φ : 𝓓_{K}(ℝ, ℝ) => q (TestFunction.ofSupportedIn hK φ)) (𝓝 0) (𝓝 0)
    change Tendsto (fun φ : 𝓓_{K}(ℝ, ℝ) => q (TestFunction.ofSupportedIn hK φ)) (𝓝 0)
      (𝓝 (q (TestFunction.ofSupportedIn hK 0))) at hzero
    have hz : q (TestFunction.ofSupportedIn hK (0 : 𝓓_{K}(ℝ, ℝ))) = 0 := by
      change q 0 = 0
      simp
    simpa only [hz] using hzero
  exact continuous_norm.comp h


end GelfandJet

end

section

open Filter MeasureTheory Set OMA.S_mo_159641 TopologicalSpace
open scoped Topology Distributions BigOperators NNReal

namespace Exterior

private def region (N n : ℕ) : Set ℝ := if n < N then univ else {x : ℝ | (n:ℝ) < |x|}

private lemma smooth (n : ℕ) (φ : Test) : ContDiff ℝ n (φ : ℝ → ℝ) :=
  φ.contDiff.of_le (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top))

private lemma norm_int (φ : Test) (n : ℕ) : Integrable (fun x => |iteratedDeriv n (φ : ℝ → ℝ) x|) := by
  apply ((smooth n φ).continuous_iteratedDeriv' n).abs.integrable_of_hasCompactSupport
  apply φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  exact hx (by simp [GelfandJet.jet_zero_off_support n φ h])

private noncomputable def piece (s : Set ℝ) (n : ℕ) : Seminorm ℝ Test :=
  Seminorm.of (fun φ : Test => ∫ x in s, |iteratedDeriv n (φ : ℝ → ℝ) x|) (by
    intro φ ψ
    rw [← integral_add (norm_int φ n).integrableOn (norm_int ψ n).integrableOn]
    apply integral_mono (norm_int (φ + ψ) n).integrableOn ((norm_int φ n).integrableOn.add (norm_int ψ n).integrableOn)
    intro x
    change |iteratedDeriv n ((φ : ℝ → ℝ) + (ψ : ℝ → ℝ)) x| ≤ _
    rw [iteratedDeriv_add (smooth n φ).contDiffAt (smooth n ψ).contDiffAt]
    exact abs_add_le _ _) (by
    intro r φ
    change (∫ x in s, |iteratedDeriv n (fun y => r * φ y) x|) = _
    simp only [iteratedDeriv_const_mul_field, abs_mul, integral_const_mul, Real.norm_eq_abs])

private lemma large_zero (K : Set ℝ) (hK : IsCompact K) (N : ℕ) :
    ∃ B : ℕ, ∀ (φ : Test), tsupport (φ : ℝ → ℝ) ⊆ K → ∀ n ∉ Finset.range B,
        piece (region N n) n φ = 0 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp hK.isBounded
  obtain ⟨b,hb⟩ := exists_nat_gt r
  refine ⟨max N b, ?_⟩
  intro φ hφ n hn
  have hh : max N b ≤ n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
  change (∫ x in region N n, |iteratedDeriv n (φ : ℝ → ℝ) x|) = 0
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have hx' : (n:ℝ) < |x| := by simpa [region,not_lt_of_ge ((le_max_left _ _).trans hh)] using hx
  have hoff : x ∉ tsupport (φ : ℝ → ℝ) := by
    intro h
    have ht := hr (hφ h)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
    have hbn : (b:ℝ) ≤ n := by exact_mod_cast (le_max_right N b).trans hh
    linarith
  simp [GelfandJet.jet_zero_off_support n φ hoff]

private lemma summable_piece (N : ℕ) (p : ℕ → ℝ) (φ : Test) :
    Summable fun n => p n * piece (region N n) n φ := by
  obtain ⟨B,hB⟩ := large_zero _ φ.hasCompactSupport N
  apply summable_of_ne_finset_zero (s := Finset.range B)
  intro n hn
  simp [hB φ (Subset.rfl) n hn]

private noncomputable def total (N : ℕ) (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) : Seminorm ℝ Test :=
  Seminorm.of (fun φ : Test => ∑' n, p n * piece (region N n) n φ) (by
    intro φ ψ
    rw [← (summable_piece N p φ).tsum_add (summable_piece N p ψ)]
    apply (summable_piece N p (φ+ψ)).tsum_le_tsum _ ((summable_piece N p φ).add (summable_piece N p ψ))
    intro n
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (map_add_le_add _ φ ψ) (hp n)) (by
    intro r φ
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [map_smul_eq_mul]
    ring)

private lemma fixed_piece (K : Compacts ℝ) (s : Set ℝ) (n : ℕ) :
    Continuous fun φ : 𝓓_{K}(ℝ, ℝ) =>
      piece s n (TestFunction.ofSupportedIn (Ω := (⊤ : Opens ℝ)) (subset_univ _) φ) := by
  let T : 𝓓_{K}(ℝ, ℝ) →L[ℝ] Test := TestFunction.ofSupportedInCLM ℝ (subset_univ _)
  let q := (piece s n).comp T.toLinearMap
  let u := ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K n
  let c : ℝ≥0 := ⟨volume.real (K : Set ℝ), ENNReal.toReal_nonneg⟩
  change Continuous q
  apply Seminorm.continuous_of_le (q := c • u)
  · change Continuous fun φ => (c:ℝ) * u φ
    exact continuous_const.mul ((ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K).continuous_seminorm n)
  intro φ
  change (∫ x in s, |iteratedDeriv n (φ : ℝ → ℝ) x|) ≤ volume.real (K : Set ℝ) * u φ
  have hi := norm_int (T φ) n
  have hoff (x : ℝ) (hx : x ∉ (K : Set ℝ)) : |iteratedDeriv n (φ : ℝ → ℝ) x| = 0 := by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simp [φ.iteratedFDeriv_zero_on_compl hx]
  calc
    _ ≤ ∫ x, |iteratedDeriv n (φ : ℝ → ℝ) x| := setIntegral_le_integral hi (Eventually.of_forall fun x => abs_nonneg _)
    _ = ∫ x in (K : Set ℝ), |iteratedDeriv n (φ : ℝ → ℝ) x| :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hoff).symm
    _ ≤ u φ * volume.real (K : Set ℝ) := by
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      apply norm_setIntegral_le_of_norm_le_const K.isCompact.measure_lt_top
      intro x hx
      rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
    _ = _ := mul_comm _ _

/-- The spatially exterior terms give a continuous seminorm. The first finitely
many orders can use the entire line. No summability assumption on the weights is needed. -/
theorem exterior_control (N : ℕ) (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) :
    ∃ q : Seminorm ℝ Test, Continuous q ∧ ∀ φ : Test,
      Summable (fun n => p n * ∫ x in (if n < N then univ else {x : ℝ | (n:ℝ) < |x|}),
        |iteratedDeriv n (φ : ℝ → ℝ) x|) ∧
      (∑' n, p n * ∫ x in (if n < N then univ else {x : ℝ | (n:ℝ) < |x|}),
        |iteratedDeriv n (φ : ℝ → ℝ) x|) ≤ q φ := by
  refine ⟨total N p hp, ?_, fun φ => ⟨summable_piece N p φ, le_rfl⟩⟩
  apply GelfandJet.continuous_seminorm_of_fixed_compacts
  intro K
  obtain ⟨B,hB⟩ := large_zero (K : Set ℝ) K.isCompact N
  let T : 𝓓_{K}(ℝ, ℝ) →L[ℝ] Test := TestFunction.ofSupportedInCLM ℝ (subset_univ _)
  have h : Continuous fun φ : 𝓓_{K}(ℝ, ℝ) =>
      ∑ n ∈ Finset.range B, p n * piece (region N n) n (T φ) :=
    continuous_finsetSum _ fun n _ => continuous_const.mul (fixed_piece K _ n)
  apply h.congr
  intro φ
  change _ = ∑' n, p n * piece (region N n) n (T φ)
  symm
  apply tsum_eq_sum
  intro n hn
  rw [hB (T φ) φ.tsupport_subset n hn,mul_zero]


end Exterior

end

section

open Filter MeasureTheory Set OMA.S_mo_159641
open scoped Topology Distributions

namespace GelfandJet

private theorem smooth_test (φ : Test) (n : ℕ) : ContDiff ℝ n (φ : ℝ → ℝ) :=
  φ.contDiff.of_le (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top))

private theorem abs_jet_integrable (φ : Test) (n : ℕ) :
    Integrable (fun x => |iteratedDeriv n (φ : ℝ → ℝ) x|) := by
  have hc := (smooth_test φ n).continuous_iteratedDeriv' n
  have hs : HasCompactSupport (iteratedDeriv n (φ : ℝ → ℝ)) := by
    apply φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hh
    exact hx (jet_zero_off_support n φ hh)
  simpa only [Real.norm_eq_abs] using (hc.integrable_of_hasCompactSupport hs).norm

private theorem jump_lipschitz (φ ψ : Test) (n : ℕ) (x : ℝ) :
    ‖jumpIntegrand n φ x - jumpIntegrand n ψ x‖ ≤
      |iteratedDeriv n ((φ-ψ : Test) : ℝ → ℝ) x| := by
  let a := iteratedDeriv n (φ : ℝ → ℝ) x
  let b := iteratedDeriv n (ψ : ℝ → ℝ) x
  change ‖(Complex.exp (a*Complex.I)-1)-(Complex.exp (b*Complex.I)-1)‖ ≤
    |iteratedDeriv n ((φ : ℝ→ℝ)-(ψ : ℝ→ℝ)) x|
  rw [iteratedDeriv_sub (smooth_test φ n).contDiffAt (smooth_test ψ n).contDiffAt]
  change _ ≤ |a-b|
  have h : (Complex.exp (a*Complex.I)-1)-(Complex.exp (b*Complex.I)-1) =
      Complex.exp (b*Complex.I)*(Complex.exp (Complex.I*((a-b:ℝ):ℂ))-1) := by
    rw [mul_sub, ← Complex.exp_add]
    push_cast
    rw [show (b:ℂ)*Complex.I+Complex.I*((a:ℂ)-(b:ℂ))=(a:ℂ)*Complex.I by ring]
    ring
  rw [h,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private def exterior (N n : ℕ) : Set ℝ :=
  if n<N then univ else {x : ℝ | (n:ℝ) < |x|}

private noncomputable def jetCost (N n : ℕ) (φ : Test) : ℝ :=
  ∫ x in exterior N n, |iteratedDeriv n (φ : ℝ → ℝ) x|

private noncomputable def remainder (p : ℕ → ℝ) (N n : ℕ) : ℝ :=
  if n<N then 0 else 8*((n:ℝ)*p n)

private theorem jump_split (φ ψ : Test) (N n : ℕ) :
    ‖(∫ x, jumpIntegrand n φ x)-(∫ x, jumpIntegrand n ψ x)‖
      ≤ jetCost N n (φ-ψ) + (if n<N then 0 else 8*(n:ℝ)) := by
  let f := fun x => jumpIntegrand n φ x-jumpIntegrand n ψ x
  have hf : Integrable f := (jumpIntegrand_integrable n φ).sub (jumpIntegrand_integrable n ψ)
  rw [← integral_sub (jumpIntegrand_integrable n φ) (jumpIntegrand_integrable n ψ)]
  change ‖∫ x, f x‖ ≤ _
  have hext (s : Set ℝ) : ‖∫ x in s, f x‖ ≤ ∫ x in s, |iteratedDeriv n ((φ-ψ : Test) : ℝ→ℝ) x| :=
    norm_integral_le_of_norm_le (abs_jet_integrable (φ-ψ) n).integrableOn (ae_of_all _ (jump_lipschitz φ ψ n))
  by_cases hn : n<N
  · simpa [jetCost,exterior,hn] using hext univ
  · let inner := Icc (-(n:ℝ)) n
    have hcompl : innerᶜ = exterior N n := by
      ext x
      simp [inner,exterior,hn,← abs_le]
    have hfour (x : ℝ) : ‖f x‖≤4 :=
      (norm_sub_le _ _).trans (by linarith [jumpIntegrand_norm_le_two n φ x,jumpIntegrand_norm_le_two n ψ x])
    have hin := norm_setIntegral_le_of_norm_le_const (f:=f) (s:=inner) (μ:=volume)
      isCompact_Icc.measure_lt_top (fun x _ => hfour x)
    have hv : volume.real inner = 2*(n:ℝ) := by
      change volume.real (Icc (-(n:ℝ)) n) = _
      rw [Real.volume_real_Icc_of_le (neg_nonpos.mpr (Nat.cast_nonneg n) |>.trans (Nat.cast_nonneg n))]; ring
    rw [hv] at hin
    have he := hext (exterior N n)
    rw [← integral_add_compl (s:=inner) measurableSet_Icc hf,hcompl]
    apply (norm_add_le _ _).trans
    rw [if_neg hn]
    unfold jetCost
    linarith

private theorem remainder_summable (p : ℕ→ℝ) (hp : ∀ n,0≤p n)
    (hm : Summable (fun n : ℕ => (n:ℝ)*p n)) (N : ℕ) :
    Summable (remainder p N) := by
  apply (hm.mul_left 8).of_norm_bounded
  intro n
  have hpos : 0 ≤ (n:ℝ)*p n := mul_nonneg (by positivity) (hp n)
  by_cases hn : n<N <;> simp [remainder,hn,Real.norm_eq_abs,abs_of_nonneg (hp n),hpos]

private theorem remainder_small (p : ℕ→ℝ) (hp : ∀ n,0≤p n)
    (hm : Summable (fun n : ℕ => (n:ℝ)*p n)) {ε : ℝ} (he : 0<ε) :
    ∃ N, ∑' n, remainder p N n < ε := by
  let w := fun n : ℕ => 8*((n:ℝ)*p n)
  have hw : Summable w := hm.mul_left 8
  have hlim : Tendsto (fun N => (∑' k,w k) - ∑ k ∈ Finset.range N, w k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(∑' k,w k))).sub hw.hasSum.tendsto_sum_nat
  obtain ⟨N,hN⟩ := (hlim.eventually (gt_mem_nhds he)).exists
  refine ⟨N,?_⟩
  have hsum := (remainder_summable p hp hm N).sum_add_tsum_nat_add N
  have hz : ∑ i∈Finset.range N, remainder p N i = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [remainder,Finset.mem_range.mp hi])
  rw [hz,zero_add] at hsum
  have htail : (fun i : ℕ => remainder p N (i+N)) = fun i => w (i+N) := by
    funext i
    simp [remainder,w]
  rw [htail] at hsum
  have htot := hw.sum_add_tsum_nat_add N
  change (∑' k,w k) - ∑ k∈Finset.range N,w k < ε at hN
  linarith

theorem continuous_markedExponent_of_control (p : ℕ→ℝ) (hp : ∀ n,0≤p n)
    (hsum : Summable p) (hm : Summable (fun n : ℕ => (n:ℝ)*p n))
    (control : ∀ N : ℕ, ∃ q : Seminorm ℝ Test, Continuous q ∧ ∀ φ : Test,
      Summable (fun n => p n * ∫ x in (if n<N then Set.univ else {x : ℝ | (n:ℝ) < |x|}),
        |iteratedDeriv n (φ : ℝ→ℝ) x|) ∧
      (∑' n, p n * ∫ x in (if n<N then Set.univ else {x : ℝ | (n:ℝ) < |x|}),
        |iteratedDeriv n (φ : ℝ→ℝ) x|) ≤ q φ) :
    Continuous (markedExponent p) := by
  apply continuous_iff_continuousAt.mpr
  intro φ
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := remainder_small p hp hm (half_pos he)
  obtain ⟨q,hq,hc⟩ := control N
  have hq0 : Tendsto (fun ψ : Test => q (ψ-φ)) (𝓝 φ) (𝓝 0) := by
    have hh : Continuous (fun ψ : Test => q (ψ-φ)) := hq.comp (continuous_id.sub continuous_const)
    simpa [ContinuousAt] using hh.continuousAt (x:=φ)
  filter_upwards [hq0.eventually (gt_mem_nhds (half_pos he))] with ψ hψ
  obtain ⟨hs,hb⟩ := hc (ψ-φ)
  change Summable (fun n => p n * jetCost N n (ψ-φ)) at hs
  change (∑' n,p n * jetCost N n (ψ-φ)) ≤ q (ψ-φ) at hb
  let f := fun (n:ℕ) (θ:Test) => (p n : ℂ)*∫ x,jumpIntegrand n θ x
  have hterm (n : ℕ) : ‖f n ψ-f n φ‖ ≤ p n*jetCost N n (ψ-φ)+remainder p N n := by
    change ‖(p n:ℂ)*_-(p n:ℂ)*_‖ ≤ _
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp n)]
    have h := mul_le_mul_of_nonneg_left (jump_split ψ φ N n) (hp n)
    by_cases hn : n<N <;> simpa [remainder,hn,mul_add,mul_comm,mul_left_comm,mul_assoc] using h
  have hi := hs.add (remainder_summable p hp hm N)
  have hn : Summable (fun n => ‖f n ψ-f n φ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hi
  rw [dist_eq_norm]
  change ‖(∑' n,f n ψ)-(∑' n,f n φ)‖<ε
  rw [← (jumpTerms_summable p hp hsum ψ).tsum_sub (jumpTerms_summable p hp hsum φ)]
  have hh := (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hterm hi)
  rw [hs.tsum_add (remainder_summable p hp hm N)] at hh
  linarith

theorem continuous_markedExponent (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hsum : Summable p) (hm : Summable (fun n : ℕ => (n:ℝ)*p n)) :
    Continuous (markedExponent p) :=
  continuous_markedExponent_of_control p hp hsum hm (fun N => Exterior.exterior_control N p hp)


end GelfandJet

end

section

open Filter MeasureTheory Set
open scoped Topology

namespace FiniteJetObstruction

/-- On one fixed finite-measure support, a continuous integrand vanishing at zero
sends uniformly small jets to exponents tending to zero. -/
theorem integral_tendsto_zero_of_small_jets
    {E : Type*} [NormedAddCommGroup E]
    {s : Set ℝ} (hs : volume s < ⊤)
    (j : ℕ → ℝ → E) (hj : ∀ m x, x ∉ s → j m x = 0)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, ∀ x ∈ s, ‖j m x‖ < δ)
    {f : E → ℂ} (hf : ContinuousAt f 0) (hzero : f 0 = 0) :
    Tendsto (fun m => ∫ x, f (j m x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs0 : 0 ≤ volume.real s := ENNReal.toReal_nonneg
  let η := ε / (volume.real s + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf η hη
  filter_upwards [hsmall δ hδ] with m hm
  simp only [dist_zero_right]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)
    (fun x hx => by rw [hj m x hx, hzero])]
  calc
    _ ≤ η * volume.real s := norm_setIntegral_le_of_norm_le_const hs fun x hx => by
      have h := hclose (x := j m x) (by simpa using hm x hx)
      simpa [hzero] using h.le
    _ < η * (volume.real s + 1) := mul_lt_mul_of_pos_left (by linarith) hη
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- A uniformly positive gap below one contradicts every alleged continuous
finite-jet exponential formula along a family with uniformly vanishing jets. -/
theorem no_representation_on_witness
    {E : Type*} [NormedAddCommGroup E]
    {s : Set ℝ} (hs : volume s < ⊤)
    (j : ℕ → ℝ → E) (hj : ∀ m x, x ∉ s → j m x = 0)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, ∀ x ∈ s, ‖j m x‖ < δ)
    (L : ℕ → ℂ) {r : ℝ} (hr : r < 1) (hgap : ∀ m, ‖L m‖ ≤ r) :
    ¬ ∃ f : E → ℂ, ContinuousAt f 0 ∧ f 0 = 0 ∧
      ∀ m, L m = Complex.exp (∫ x, f (j m x)) := by
  rintro ⟨f, hf, hzero, hL⟩
  have h := integral_tendsto_zero_of_small_jets hs j hj hsmall hf hzero
  have h' : Tendsto L atTop (𝓝 1) := by
    simpa only [← hL, Complex.exp_zero, Function.comp_def] using
      (Complex.continuous_exp.continuousAt (x := 0)).tendsto.comp h
  have hle := le_of_tendsto h'.norm (Eventually.of_forall hgap)
  simpa using (not_lt_of_ge hle) (by simpa using hr)

end FiniteJetObstruction

end

section

open Filter MeasureTheory Set
open scoped Topology

namespace FiniteJetObstruction

/-- Real parts of all other jumps can only strengthen a bound from one mark. -/
theorem norm_exp_tsum_le_of_mark {b : ℕ → ℂ} (hs : Summable b)
    (hn : ∀ i, (b i).re ≤ 0) (k : ℕ) :
    ‖Complex.exp (∑' i, b i)‖ ≤ Real.exp (b k).re := by
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.re_tsum hs]
  have hsr : Summable (fun i => (b i).re) := (RCLike.hasSum_re ℂ hs.hasSum).summable
  have hs' : Summable (fun i : ℕ => if i = k then (b k).re else 0) :=
    (hasSum_single k (fun i hi => by simp [hi])).summable
  calc
    _ ≤ ∑' i : ℕ, if i = k then (b k).re else 0 := hsr.tsum_le_tsum (fun i => by
      by_cases h : i = k
      · simp [h]
      · simpa [h] using hn i) hs'
    _ = _ := by simp

/-- Restricting the loss to any measurable window provides an upper bound for
the real part of one Poisson jump exponent; no estimates on its complement are needed. -/
theorem jump_re_le_window (v : ℝ → ℝ)
    (hint : Integrable (fun t => Complex.exp ((v t : ℂ) * Complex.I) - 1))
    (s : Set ℝ) :
    (∫ t, Complex.exp ((v t : ℂ) * Complex.I) - 1).re ≤
      -(∫ t in s, (1 - Real.cos (v t))) := by
  have he : (fun t => -(Complex.exp ((v t : ℂ) * Complex.I) - 1).re)
      = (fun t => 1 - Real.cos (v t)) := by
    funext t
    simp [Complex.exp_ofReal_mul_I_re]
  have hreal : Integrable (fun t => 1 - Real.cos (v t)) := by
    rw [← he]
    exact hint.re.neg
  have h := setIntegral_le_integral (s := s) hreal
    (ae_of_all _ (fun t => sub_nonneg.mpr (Real.cos_le_one (v t))))
  have hwhole : (∫ t, 1 - Real.cos (v t)) =
      -(∫ t, Complex.exp ((v t : ℂ) * Complex.I) - 1).re := by
    rw [← he, integral_neg]
    exact congrArg Neg.neg (integral_re hint)
  linarith


end FiniteJetObstruction

end

section

namespace JetOscillation
open Real Set Filter MeasureTheory
open scoped Distributions Topology BigOperators

noncomputable def cutoff : ContDiffBump (0 : ℝ) := ⟨8, 9, by norm_num, by norm_num⟩

abbrev Test := 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)

noncomputable def freq (m : ℕ) : ℝ := (m : ℝ) + 1
lemma freq_ge (m : ℕ) : 1 ≤ freq m := by simp [freq]
lemma freq_pos (m : ℕ) : 0 < freq m := zero_lt_one.trans_le (freq_ge m)

noncomputable def wave (m : ℕ) : ℝ → ℝ := fun x => cos (freq m*x)
noncomputable def witness (k m : ℕ) : Test :=
  ⟨fun x => (cutoff x * wave m x) / (freq m)^k,
   (cutoff.contDiff.mul (by unfold wave; fun_prop)).div_const _,
   by
     change HasCompactSupport ((⇑cutoff * wave m) * fun _ => ((freq m)^k)⁻¹)
     exact cutoff.hasCompactSupport.mul_right.mul_right,
   Set.subset_univ _⟩

lemma witness_support (k m : ℕ) :
    tsupport (witness k m : ℝ → ℝ) ⊆ Metric.closedBall 0 9 := by
  change tsupport ((⇑cutoff * wave m) * fun _ => ((freq m)^k)⁻¹) ⊆ _
  exact tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans cutoff.tsupport_eq.subset)

lemma iter_support (j : ℕ) (f : ℝ → ℝ) : tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

lemma witness_deriv_outside (k m j : ℕ) {x : ℝ} (hx : x ∉ Metric.closedBall 0 9) :
    iteratedDeriv j (witness k m : ℝ → ℝ) x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hx (witness_support k m (iter_support j _ h))

lemma witness_deriv_core (k m : ℕ) {x : ℝ} (hx : x ∈ Icc 0 (2*π)) :
    iteratedDeriv k (witness k m : ℝ → ℝ) x = iteratedDeriv k cos (freq m*x) := by
  have hb : x ∈ Metric.ball (0 : ℝ) cutoff.rIn := by
    change dist x 0 < 8
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
    linarith [hx.2, Real.pi_lt_four]
  have h : (witness k m : ℝ → ℝ) =ᶠ[𝓝 x] (fun t => wave m t / freq m ^ k) := by
    filter_upwards [cutoff.eventuallyEq_one_of_mem_ball hb] with y hy
    change cutoff y = 1 at hy
    change cutoff y * _ / _ = _
    rw [hy,one_mul]
  rw [h.iteratedDeriv_eq k]
  simp only [wave,iteratedDeriv_div_const,iteratedDeriv_comp_const_mul Real.contDiff_cos]
  field_simp [ne_of_gt (freq_pos m)]

noncomputable def loss (t : ℝ) : ℝ := 1-Real.cos (Real.cos t)
noncomputable def lossMass : ℝ := ∫ x in (0:ℝ)..(2*π), loss x

lemma loss_continuous : Continuous loss := by unfold loss; fun_prop
lemma loss_periodic : Function.Periodic loss (2*π) :=
  fun x => by simp [loss]

lemma lossMass_pos : 0 < lossMass := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ : ℝ => (0:ℝ)) (g := loss) (a := 0) (b := 2*π) (by positivity)
    continuousOn_const loss_continuous.continuousOn (fun x _ => sub_nonneg.mpr (Real.cos_le_one _))
    (show ∃ x ∈ Icc (0:ℝ) (2*π), 0 < loss x from
      ⟨0, ⟨le_rfl,by positivity⟩, by
        simp only [loss,Real.cos_zero]
        exact sub_pos.mpr (by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 0 by norm_num) (show (1:ℝ) ≤ π by linarith [Real.pi_gt_three]) (show (0:ℝ) < 1 by norm_num))⟩)
  simpa [lossMass] using h

lemma loss_integral (m : ℕ) (phase : ℝ) :
    (∫ x in (0 : ℝ)..(2*π), loss (freq m*x+phase)) = lossMass := by
  let f : ℝ → ℝ := fun x => loss (x+phase)
  have hp : Function.Periodic f (2*π) := fun x => by
    dsimp [f]; rw [show x+2*π+phase = (x+phase)+2*π by ring,loss_periodic]
  have hc : Continuous f := loss_continuous.comp (continuous_id.add continuous_const)
  have hm := hp.intervalIntegral_add_zsmul_eq (m+1 : ℤ) 0 (fun a b => hc.intervalIntegrable a b)
  have hb : (∫ x in (0:ℝ)..(2*π), f x) = lossMass := by
    unfold f lossMass
    rw [intervalIntegral.integral_comp_add_right]
    simpa [add_comm] using loss_periodic.intervalIntegral_add_eq phase 0
  change (∫ x in (0:ℝ)..(2*π), f (freq m*x)) = _
  rw [intervalIntegral.integral_comp_mul_left f (freq_pos m).ne',mul_zero]
  simp only [zsmul_eq_mul,Int.cast_add,Int.cast_natCast,Int.cast_one,zero_add,hb] at hm
  rw [show freq m * (2*π) = ((m:ℝ)+1)*(2*π) by rfl,hm]
  change (freq m)⁻¹*(freq m*lossMass) = _
  field_simp [(freq_pos m).ne']

lemma cos_deriv_phase (k : ℕ) :
    iteratedDeriv k cos = fun x => cos (x + (k:ℝ)*(π/2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    ext x
    have h := (Real.hasDerivAt_cos (x+(k:ℝ)*(π/2))).comp x ((hasDerivAt_id x).add_const ((k:ℝ)*(π/2)))
    change deriv (fun x : ℝ => cos (x+(k:ℝ)*(π/2))) x = _
    rw [show x+((k+1:ℕ):ℝ)*(π/2) = (x+(k:ℝ)*(π/2))+π/2 by push_cast; ring,Real.cos_add_pi_div_two]
    simpa [Function.comp_def] using h.deriv

theorem witness_loss_integral (k m : ℕ) :
    (∫ x in (0:ℝ)..(2*π), 1-cos (iteratedDeriv k (witness k m : ℝ → ℝ) x)) = lossMass := by
  rw [← loss_integral m ((k:ℝ)*(π/2))]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by positivity)] at hx
  change 1-cos (iteratedDeriv k (witness k m : ℝ → ℝ) x) = _
  rw [witness_deriv_core k m hx,cos_deriv_phase]
  rfl

private lemma cutoff_deriv_bound (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv i cutoff x| ≤ C := by
  have hcomp : HasCompactSupport (iteratedDeriv i cutoff) := by
    induction i with
    | zero => simpa using cutoff.hasCompactSupport
    | succ i ih => simpa only [iteratedDeriv_succ] using ih.deriv
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuous (cutoff.contDiff.continuous_iteratedDeriv' i)
  exact ⟨C,(norm_nonneg _).trans (hC 0),by simpa [Real.norm_eq_abs] using hC⟩

private lemma wave_deriv_bound (r m : ℕ) (x : ℝ) :
    |iteratedDeriv r (wave m) x| ≤ (freq m)^r := by
  have he : iteratedDeriv r (wave m) x = freq m ^ r * iteratedDeriv r cos (freq m*x) :=
    congrFun (iteratedDeriv_comp_const_mul (n := r) Real.contDiff_cos (freq m)) x
  rw [he, abs_mul, abs_of_pos (pow_pos (freq_pos _) _)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_cos_le_one r _) (pow_nonneg (freq_pos _).le _)).trans_eq (mul_one _)

theorem lower_derivative_bound {j k : ℕ} (hjk : j < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m x, |iteratedDeriv j (witness k m : ℝ → ℝ) x| ≤ C / freq m := by
  choose B hB hbound using cutoff_deriv_bound
  let C : ℝ := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * B i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hB _))
  refine ⟨C,hC,?_⟩
  intro m x
  have hw {r : ℕ} (hr : r ≤ j) : |iteratedDeriv r (wave m) x| ≤ freq m ^ j :=
    (wave_deriv_bound r m x).trans (pow_le_pow_right₀ (freq_ge m) hr)
  have hprod : |iteratedDeriv j (⇑cutoff * wave m) x| ≤ C * freq m ^ j := by
    have hs : ContDiff ℝ j (wave m) := by unfold wave; fun_prop
    rw [iteratedDeriv_mul cutoff.contDiffAt hs.contDiffAt,show C * freq m ^ j =
        ∑ i ∈ Finset.range (j+1), ((j.choose i : ℝ) * B i) * freq m ^ j by dsimp [C]; rw [Finset.sum_mul]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hbound i x) (Nat.cast_nonneg _))
      (hw (Nat.sub_le _ _)) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB i))
  change |iteratedDeriv j (fun x => (⇑cutoff * wave m) x / freq m ^ k) x| ≤ _
  rw [iteratedDeriv_div_const,abs_div,abs_of_pos (pow_pos (freq_pos _) _)]
  apply (div_le_div_of_nonneg_right hprod (pow_nonneg (freq_pos _).le _)).trans
  apply (div_le_div_iff₀ (pow_pos (freq_pos _) _) (freq_pos _)).mpr
  rw [mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (freq_ge _) hjk) hC

/-- Uniform decay of the norm of the entire finite jet on the real line. -/
theorem uniform_jets (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
      ‖(fun i : Fin (N+1) => iteratedDeriv i.val (witness (N+1) m : ℝ → ℝ) x)‖ < δ := by
  have h (i : Fin (N+1)) : ∀ᶠ m : ℕ in atTop, ∀ x,
      |iteratedDeriv i.val (witness (N+1) m : ℝ → ℝ) x| < δ := by
    obtain ⟨C, _, hb⟩ := lower_derivative_bound i.isLt
    obtain ⟨u,hu⟩ := exists_nat_gt (C/δ)
    filter_upwards [eventually_ge_atTop u] with m hm
    intro x
    apply (hb m x).trans_lt
    apply (div_lt_iff₀ (freq_pos m)).mpr
    have hu' := (div_lt_iff₀ hδ).mp hu
    have hum : (u:ℝ) ≤ freq m := by unfold freq; exact_mod_cast (show u ≤ m+1 by omega)
    linarith [mul_le_mul_of_nonneg_right hum hδ.le]
  filter_upwards [Filter.eventually_all.mpr h] with m hm
  intro x
  apply (pi_norm_lt_iff hδ).mpr
  intro i
  exact hm i x

end JetOscillation

end

section

open Filter MeasureTheory Set OMA.S_mo_159641
open scoped Topology

namespace GelfandJet

/-- Lower bound on the loss of a single marked derivative, uniform over frequency. -/
theorem witness_modulus (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hs : Summable p)
    (k m : ℕ) :
    ‖Complex.exp (markedExponent p (JetOscillation.witness k m))‖ ≤
      Real.exp (p k * (-JetOscillation.lossMass)) := by
  let φ := JetOscillation.witness k m
  let b n := (p n : ℂ) * ∫ t, jumpIntegrand n φ t
  have hr (n : ℕ) : (b n).re = p n * (∫ t, jumpIntegrand n φ t).re := by
    simp [b, Complex.mul_re]
  have hn (n : ℕ) : (b n).re ≤ 0 := by
    rw [hr]
    apply mul_nonpos_of_nonneg_of_nonpos (hp _)
    have H := FiniteJetObstruction.jump_re_le_window (iteratedDeriv n (φ : ℝ → ℝ))
      (jumpIntegrand_integrable n φ) (∅ : Set ℝ)
    simpa [jumpIntegrand] using H
  have hk := FiniteJetObstruction.jump_re_le_window (iteratedDeriv k (φ : ℝ → ℝ))
    (jumpIntegrand_integrable k φ) (Set.Ioc 0 (2 * Real.pi))
  have he := JetOscillation.witness_loss_integral k m
  rw [intervalIntegral.integral_of_le (by positivity)] at he
  change (∫ t, jumpIntegrand k φ t).re ≤
    -(∫ t in Ioc 0 (2 * Real.pi), 1 - Real.cos (iteratedDeriv k (φ : ℝ → ℝ) t)) at hk
  rw [show (∫ t in Ioc 0 (2 * Real.pi), 1 - Real.cos (iteratedDeriv k (φ : ℝ → ℝ) t)) =
      JetOscillation.lossMass from he] at hk
  change ‖Complex.exp (∑' n, b n)‖ ≤ _
  apply (FiniteJetObstruction.norm_exp_tsum_le_of_mark
    (jumpTerms_summable p hp hs φ) hn k).trans
  exact Real.exp_le_exp.mpr ((hr k).trans_le (mul_le_mul_of_nonneg_left hk (hp k)))

theorem marked_not_finite (p : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hs : Summable p) :
    ¬ ∃ (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℂ), Continuous f ∧ f 0 = 0 ∧
      ∀ φ : Test, Complex.exp (markedExponent p φ) = Complex.exp (∫ x, f (jet n φ x)) := by
  rintro ⟨N, f, hf, hzero, hformula⟩
  let φ := JetOscillation.witness (N+1)
  let s := Metric.closedBall (0 : ℝ) 9
  have hsvol : volume s < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have hoff (m : ℕ) (x : ℝ) (hx : x ∉ s) : jet N (φ m) x = 0 := by
    funext i
    exact JetOscillation.witness_deriv_outside _ _ _ hx
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ m : ℕ in atTop,
      ∀ x ∈ s, ‖jet N (φ m) x‖ < δ := by
    filter_upwards [JetOscillation.uniform_jets N hδ] with m hm
    exact fun x _ => hm x
  have hr : Real.exp (p (N+1) * (-JetOscillation.lossMass)) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (hp _) (neg_neg_of_pos JetOscillation.lossMass_pos))
  apply FiniteJetObstruction.no_representation_on_witness hsvol
    (fun m => jet N (φ m)) hoff hsmall (fun m => Complex.exp (markedExponent p (φ m)))
    hr (fun m => witness_modulus p (fun i => (hp i).le) hs (N+1) m)
  exact ⟨f, hf.continuousAt, hzero, fun m => hformula (φ m)⟩


end GelfandJet

end

section

open GelfandJet OMA.S_mo_159641

namespace GelfandJet

/-- A continuous marked characteristic functional with all derivative orders present
contradicts the finite-jet assertion. The constructor is fixed across all orders. -/
theorem disproof_of_continuity (p : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hs : Summable p)
    (hc : Continuous (fun φ => Complex.exp (markedExponent p φ))) :
    ¬ (type_of% @OMA.S_mo_159641.main) := by
  intro h
  let L : Test → ℂ := fun φ => Complex.exp (markedExponent p φ)
  exact marked_not_finite p hp hs
    (h L (exp_markedExponent_normalized p) hc
      (fun k φ => markedExponent_posSemidef p (fun i => (hp i).le) hs φ)
      (exp_markedExponent_stationary p)
      (exp_markedExponent_independentValues p (fun i => (hp i).le) hs))


end GelfandJet

end

section

namespace GelfandJet

/-- iid mark probabilities in the written counterexample. -/
noncomputable def markWeight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n+1)

theorem markWeight_pos (n : ℕ) : 0 < markWeight n := by
  unfold markWeight
  positivity

theorem markWeight_summable : Summable markWeight := by
  change Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1))
  simpa [markWeight, pow_succ] using
    (summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_right (1/2 : ℝ)

theorem markWeight_firstMoment : Summable (fun n : ℕ => (n : ℝ) * markWeight n) := by
  simpa [markWeight, pow_succ, mul_assoc] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2 : ℝ)) (by norm_num)).mul_right (1/2 : ℝ)

end GelfandJet

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159641.main) := by
  apply GelfandJet.disproof_of_continuity GelfandJet.markWeight GelfandJet.markWeight_pos
    GelfandJet.markWeight_summable
  exact Complex.continuous_exp.comp (GelfandJet.continuous_markedExponent _
    (fun n => (GelfandJet.markWeight_pos n).le) GelfandJet.markWeight_summable
    GelfandJet.markWeight_firstMoment)
