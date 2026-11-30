import Mathlib

/-!
# Distinct products of eight residues for primes at least 67

The DKSS, power-map, Ryser, and cast lemmas below are adapted under Apache-2.0
from @KeyJayY's proof in lefttosolve2/open-math-agents PR #117418.
The parent reduction is by @ethduke.
That proof covers a different prime range.
Dasgupta, Károlyi, Serra and Szegedy, *Transversals of additive Latin squares*,
Lemmas 4 and 5, give the algebraic criterion.
-/

namespace SunEight

open Finset Matrix

/-- Dasgupta, Károlyi, Serra and Szegedy, *Transversals of additive Latin
squares*, Lemma 5. Reindexing one permanent sum suffices over any commutative ring. -/
theorem vandermonde_sum_det {K : Type*} [CommRing K] {n : ℕ} (a b : Fin n → K) :
    (∑ π : Equiv.Perm (Fin n), (vandermonde (fun i => b i * a (π i))).det) =
      (vandermonde b).det * (vandermonde a).permanent := by
  classical
  let A (π : Equiv.Perm (Fin n)) : K := ∏ i : Fin n, a (π i) ^ (i : ℕ)
  let B (τ : Equiv.Perm (Fin n)) : K :=
    ((Equiv.Perm.sign τ : ℤ) : K) * ∏ i : Fin n, b (τ i) ^ (i : ℕ)
  have hx (π : Equiv.Perm (Fin n)) :
      (vandermonde (fun i => b i * a (π i))).det = ∑ τ : Equiv.Perm (Fin n), B τ * A (π * τ) := by
    simp only [Matrix.det_apply', Matrix.vandermonde_apply, mul_pow, Finset.prod_mul_distrib,
      A, B, Equiv.Perm.mul_apply, mul_assoc]
  rw [show (vandermonde b).det = ∑ τ : Equiv.Perm (Fin n), B τ by
    simp only [Matrix.det_apply', Matrix.vandermonde_apply, B]]
  change _ = (∑ τ : Equiv.Perm (Fin n), B τ) * ∑ π : Equiv.Perm (Fin n), A π
  simp_rw [hx]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg (B τ * ·) ((Group.mulRight_bijective τ).sum_comp A)

/-- Lemma 4 of Dasgupta–Károlyi–Serra–Szegedy. Rows may repeat. -/
theorem permanent_distinct_products {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (a b : Fin n → K) (ha : (vandermonde a).permanent ≠ 0) (hb : Function.Injective b) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => b (σ i) * a i) := by
  classical
  have hs : (∑ π : Equiv.Perm (Fin n), (vandermonde (fun i => b i * a (π i))).det) ≠ 0 := by
    rw [vandermonde_sum_det]
    exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hb) ha
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hi := Matrix.det_vandermonde_ne_zero_iff.mp hπ
  refine ⟨π.symm, ?_⟩
  intro i j h
  apply π.symm.injective
  apply hi
  simpa using h

/-- Applying the power map to both lists preserves any proposed product equality.
Only injectivity on the indexed column values is needed for the powered list. -/
theorem permanent_distinct_products_pow {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (a b : Fin n → K) (d : ℕ) (ha : (vandermonde (fun i => a i ^ d)).permanent ≠ 0)
    (hb : Function.Injective (fun i => b i ^ d)) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => b (σ i) * a i) := by
  obtain ⟨σ, hσ⟩ := permanent_distinct_products (fun i => a i ^ d) (fun i => b i ^ d) ha hb
  refine ⟨σ, fun {i j} h => hσ ?_⟩
  simpa only [mul_pow] using congrArg (fun x : K => x ^ d) h

/-- The powered permanent criterion on a finite set, with its original elements as output. -/
theorem rainbow_of_permanent_pow {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (a : Fin n → K) (S : Finset K) (hn : S.card = n) (d : ℕ)
    (ha : (vandermonde (fun i => a i ^ d)).permanent ≠ 0)
    (hp : Set.InjOn (fun x : K => x ^ d) (S : Set K)) :
    ∃ b : Fin n → K, Function.Injective b ∧ Set.range b = (S : Set K) ∧
      Function.Injective (fun i => b i * a i) := by
  classical
  let e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq (show Fintype.card ↥S = n by
    simpa only [Fintype.card_coe] using hn)).symm
  let b (i : Fin n) : K := (e i).val
  have hb : Function.Injective b := Subtype.val_injective.comp e.injective
  have hbp : Function.Injective (fun i => b i ^ d) :=
    fun i j h => hb (hp (e i).property (e j).property h)
  obtain ⟨σ, hs⟩ := permanent_distinct_products_pow a b d ha hbp
  refine ⟨fun i => b (σ i), hb.comp σ.injective, ?_, hs⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (e (σ i)).property
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨σ.symm i, by simp [b,hi]⟩

/-- A positive exponent coprime to the multiplicative group order also permutes the entire
prime field, including zero. -/
theorem prime_field_pow_injective {p d : ℕ} [hp : Fact p.Prime]
    (hd : 0 < d) (hc : (p - 1).Coprime d) :
    Function.Injective (fun z : ZMod p => z ^ d) := by
  have hcard : (Nat.card (ZMod p)ˣ).Coprime d := by
    rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  intro x y he
  by_cases hx : x = 0
  · subst x
    have hy : y ^ d = 0 := by simpa only [zero_pow hd.ne'] using he.symm
    exact (eq_zero_of_pow_eq_zero hy).symm
  by_cases hy : y = 0
  · subst y
    exact (hx (eq_zero_of_pow_eq_zero (n := d) (by simpa only [zero_pow hd.ne'] using he))).elim
  let u := Units.mk0 x hx
  let v := Units.mk0 y hy
  have e : u ^ d = v ^ d := Units.ext (by
    simpa only [Units.val_pow_eq_pow_val, u, v, Units.val_mk0] using he)
  simpa only [u, v, Units.val_mk0] using congrArg Units.val (hcard.pow_left_bijective.injective e)

/-- A single nonvanishing twisted Vandermonde permanent suffices uniformly in the column set. -/
theorem rainbow_mod_prime_of_permanent_twist {p n : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    (hn : S.card = n) (d : ℕ) (hd : 0 < d) (hc : (p - 1).Coprime d)
    (hper : (vandermonde (fun i : Fin n => (((i.val + 1 : ℕ) : ZMod p) ^ d))).permanent ≠ 0) :
    ∃ b : Fin n → ZMod p, Function.Injective b ∧ Set.range b = (S : Set (ZMod p)) ∧
      Function.Injective (fun i : Fin n => b i * ((i.val + 1 : ℕ) : ZMod p)) :=
  rainbow_of_permanent_pow _ S hn d hper (prime_field_pow_injective hd hc).injOn

/-- Ryser's permanent formula, with the subset indexing the excluded rows. -/
theorem permanent_ryser {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) :
    M.permanent = ∑ t ∈ (univ : Finset ι).powerset,
      (-1 : ℤ) ^ t.card • ∏ j : ι, ∑ i ∈ tᶜ, M i j := by
  classical
  let avoid (r : ι) : Finset (ι → ι) := univ.filter (fun f => ∀ j, f j ≠ r)
  let weight (f : ι → ι) : R := ∏ j, M (f j) j
  have hsurj (f : ι → ι) :
      f ∈ (univ : Finset ι).inf (fun i => (avoid i)ᶜ) ↔ Function.Surjective f := by
    simp [Finset.mem_inf, avoid, Function.Surjective]
  have hper : M.permanent =
      ∑ f ∈ (univ : Finset ι).inf (fun i => (avoid i)ᶜ), weight f := by
    unfold Matrix.permanent
    refine Finset.sum_bij (fun (σ : Equiv.Perm ι) _ => (σ : ι → ι))
      (fun σ _ => (hsurj _).2 σ.surjective) (fun _ _ _ _ h => Equiv.ext (congrFun h))
      (fun f hf => ?_) (fun _ _ => rfl)
    exact ⟨Equiv.ofBijective f ((hsurj f).1 hf).bijective_of_finite, mem_univ _, rfl⟩
  rw [hper, Finset.inclusion_exclusion_sum_inf_compl]
  refine Finset.sum_congr rfl fun t _ => congrArg (fun z : R => (-1 : ℤ) ^ t.card • z) ?_
  have hinf : t.inf avoid = Fintype.piFinset (fun _ : ι => tᶜ) := by
    ext f
    simp only [Finset.mem_inf, avoid, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, Finset.mem_compl]
    exact ⟨fun h j hj => h (f j) hj j rfl, fun h i hi j e => h j (e.symm ▸ hi)⟩
  rw [hinf]
  exact Finset.sum_prod_piFinset _ (fun j i => M i j)

private theorem zmod_ne_zero_of_remainder {p : ℕ} {z m r : ℤ}
    (hr : ¬ (p : ℤ) ∣ r) (hm : (p : ℤ) ∣ m) (hv : z % m = r) : (z : ZMod p) ≠ 0 := by
  intro h
  have hd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 h
  have hdiff : (p : ℤ) ∣ z % m - z := hm.trans Int.dvd_emod_sub_self
  apply hr
  rw [← hv]
  simpa only [sub_add_cancel] using dvd_add hdiff hd

private theorem cast_interval_permanent {p n : ℕ} (d : ℕ) :
    (((vandermonde (fun i : Fin n => ((i.val + 1 : ℕ) : ℤ) ^ d)).permanent : ℤ) : ZMod p) =
      (vandermonde (fun i : Fin n => ((i.val + 1 : ℕ) : ZMod p) ^ d)).permanent := by
  simp only [Matrix.permanent, vandermonde_apply, Int.cast_sum, Int.cast_prod,
    Int.cast_pow, Int.cast_natCast]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem ordinary_permanent :
    (vandermonde (fun i : Fin 8 => ((i.val + 1 : ℕ) : ℤ) ^ 1)).permanent =
      280486193644638162542592 := by
  rw [permanent_ryser]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem cube_residue :
    (vandermonde (fun i : Fin 8 => ((i.val + 1 : ℕ) : ℤ) ^ 3)).permanent %
      13910647 = 8501246 := by
  rw [permanent_ryser]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem fifth_residue :
    (vandermonde (fun i : Fin 8 => ((i.val + 1 : ℕ) : ℤ) ^ 5)).permanent %
      380557 = 228432 := by
  rw [permanent_ryser]
  decide +kernel

private theorem ordinary_factors {p : ℕ} (hp : p.Prime) (hl : 67 ≤ p)
    (h : p ∣ 280486193644638162542592) :
    p = 3257 ∨ p = 4271 ∨ p = 380557 := by
  rw [show (280486193644638162542592 : ℕ) =
    2^13 * 3^4 * 7 * 11 * 17 * 61 * 3257 * 4271 * 380557 by decide] at h
  simp only [hp.dvd_mul] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 7) h
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 11) h
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 17) h
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 61) h
    omega
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num1 : Nat.Prime 3257)).mp h)
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num1 : Nat.Prime 4271)).mp h))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num1 : Nat.Prime 380557)).mp h))

/-- At least one of the first, third and fifth powers is a valid DKSS
certificate in each prime field of cardinality at least 67. -/
theorem eight_twist {p : ℕ} [hp : Fact p.Prime] (hl : 67 ≤ p) :
    ∃ d : ℕ, 0 < d ∧ (p-1).Coprime d ∧
      (vandermonde (fun i : Fin 8 => (((i.val+1 : ℕ) : ZMod p)^d))).permanent ≠ 0 := by
  by_cases h : p ∣ 280486193644638162542592
  · rcases ordinary_factors hp.out hl h with rfl | rfl | rfl
    · refine ⟨3, by decide, by decide, ?_⟩
      rw [← cast_interval_permanent]
      exact zmod_ne_zero_of_remainder (by decide) (by decide) cube_residue
    · refine ⟨3, by decide, by decide, ?_⟩
      rw [← cast_interval_permanent]
      exact zmod_ne_zero_of_remainder (by decide) (by decide) cube_residue
    · refine ⟨5, by decide, by decide, ?_⟩
      rw [← cast_interval_permanent]
      exact zmod_ne_zero_of_remainder (by decide) (by decide) fifth_residue
  · refine ⟨1, by decide, Nat.coprime_one_right _, ?_⟩
    rw [← cast_interval_permanent, ordinary_permanent]
    intro hz
    have hint : (p : ℤ) ∣ (280486193644638162542592 : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    exact h (by exact_mod_cast hint)

/-- Every eight-element subset of a prime field of order at least 67 admits a
numbering for which all eight indexed products are distinct. -/
theorem rainbow_eight {p : ℕ} [Fact p.Prime] (hl : 67 ≤ p)
    (B : Finset (ZMod p)) (hB : B.card = 8) :
    ∃ b : Fin 8 → ZMod p, Function.Injective b ∧ Set.range b = (B : Set (ZMod p)) ∧
      Function.Injective (fun i : Fin 8 => b i * ((i.val + 1 : ℕ) : ZMod p)) := by
  obtain ⟨d, hd, hc, hm⟩ := eight_twist hl
  exact rainbow_mod_prime_of_permanent_twist B hB d hd hc hm

#print axioms rainbow_eight

end SunEight
