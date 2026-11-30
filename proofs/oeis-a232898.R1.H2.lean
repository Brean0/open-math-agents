import OMAReductions.R_oeis_a232898_R1

-- Credit: @Brean0. The prime-power CRT and carry-count lemmas adapt the parent
-- reduction for Zhi-Wei Sun’s OEIS A232898.

namespace SunEven
open Finset

/-- The carry-count estimate and near-end identity below follow the original
OEIS A232898 R1 reduction, using Mathlib's Kummer formula for binomial coefficients. -/
private lemma odd_count {p k : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hcarry : ∀ i ∈ S, 0 < i ∧ p^i ≤ k%p^i + k%p^i) :
    S.card ≤ (Nat.centralBinom k).factorization p := by
  have hcount : (Nat.centralBinom k).factorization p =
      ((Ico 1 (Nat.log p (k+k)+1)).filter
        (fun i => p^i ≤ k%p^i + k%p^i)).card := by
    simpa only [Nat.centralBinom, two_mul] using
      (Nat.factorization_choose' (n := k) (k := k) hp (Nat.lt_succ_self _))
  rw [hcount]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hip,hc⟩ := hcarry i hi
  have hle := hc.trans (Nat.add_le_add (Nat.mod_le k (p^i)) (Nat.mod_le k (p^i)))
  have hl := Nat.le_log_of_pow_le hp.one_lt hle
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hip,by omega⟩,hc⟩

private lemma odd_near {A Q k b : ℕ} (hAQ : Q ≤ A)
    (hb : b < Q) (h : k+Q ≡ b [MOD A]) : k%A = A-Q+b := by
  have ht : (A-Q+b)+Q ≡ b [MOD A] := by
    rw [show (A-Q+b)+Q=b+A by omega]
    exact Nat.ModEq.add_left b (Nat.modEq_zero_iff_dvd.mpr (dvd_refl A))
  have hcong := Nat.ModEq.add_right_cancel' Q (h.trans ht.symm)
  change k%A = (A-Q+b)%A at hcong
  rwa [Nat.mod_eq_of_lt (show A-Q+b<A by omega)] at hcong

/-- Lower all the top digits by an optional multiple of the last place.
At smaller places this perturbation is invisible, and at the last place
it preserves the carry exactly when the new representative stays in the upper half. -/
private lemma odd_block {p a s b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : b < p^a)
    (hs : p^(2*a-1) ∣ s) (hhalf : 2*(p^a+s) ≤ p^(2*a)) :
    let t := p^(2*a)-(p^a+s)+b
    t ≡ b [MOD p^a] ∧ ∀ k : ℕ, k ≡ t [MOD p^(2*a)] → p^a ∣ Nat.centralBinom k := by
  let Q := p^a
  let M := p^(2*a)
  let t := M-(Q+s)+b
  have hb' : b < Q := hb
  have hhalf' : 2*(Q+s) ≤ M := hhalf
  have hte : t+Q+s = M+b := by dsimp [t]; omega
  have htlt : t < M := by dsimp [t]; omega
  have htHalf : M ≤ t+t := by omega
  have congr_sub (i : ℕ) (hi : i ≤ 2*a-1) :
      t+Q ≡ b [MOD p^i] := by
    have hs' : p^i ∣ s := (pow_dvd_pow p hi).trans hs
    have hm' : p^i ∣ M := pow_dvd_pow p (by omega)
    have he := (Nat.modEq_zero_iff_dvd.mpr hs').add_left (t+Q)
    have hg := (Nat.modEq_zero_iff_dvd.mpr hm').add_right b
    rw [add_zero] at he
    rw [zero_add] at hg
    exact he.symm.trans (hte ▸ hg)
  constructor
  · have h := congr_sub a (by omega)
    simpa [Q,Nat.ModEq] using h
  intro k hk
  change k ≡ t [MOD M] at hk
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos k).ne').mpr
  rw [← show (Ico (a+1) (2*a+1)).card = a by simp; omega]
  apply odd_count hp
  intro i hi
  obtain ⟨hil,hih⟩ := mem_Ico.mp hi
  refine ⟨by omega,?_⟩
  by_cases hit : i=2*a
  · subst i
    change M ≤ k%M + k%M
    have he : k%M = t := Eq.trans hk (Nat.mod_eq_of_lt htlt)
    rwa [he]
  · have hcut : i ≤ 2*a-1 := by omega
    have hki : k+Q ≡ b [MOD p^i] :=
      ((hk.of_dvd (pow_dvd_pow p (by omega : i ≤ 2*a))).add_right Q).trans (congr_sub i hcut)
    have hdbl : 2*Q ≤ p^i := calc
      2*Q ≤ p*Q := Nat.mul_le_mul_right _ hp.two_le
      _ = p^(a+1) := by dsimp [Q]; ring
      _ ≤ p^i := Nat.pow_le_pow_right hp.pos hil
    rw [odd_near (by omega : Q≤p^i) hb' hki]
    omega

/-- For p≥5, or for a≥2 with p odd, an arbitrary forbidden residue can be avoided
by lowering the highest digit of the usual block of carries. -/
theorem odd_choices {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) (r bad : ℕ) :
    ∃ t : ℕ, t ≡ r [MOD p^a] ∧ ((5 ≤ p ∨ 2 ≤ a) → ¬ bad ≡ t [MOD p^(2*a)]) ∧
      ∀ k : ℕ, k ≡ t [MOD p^(2*a)] → p^a ∣ Nat.centralBinom k := by
  let Q := p^a
  let M := p^(2*a)
  let H := p^(2*a-1)
  let b := r%Q
  let t₀ := M-(Q+0)+b
  let t₁ := M-(Q+H)+b
  have hq : 0 < Q := pow_pos hp.pos _
  have hh : 0 < H := pow_pos hp.pos _
  have hb : b < Q := Nat.mod_lt _ hq
  have hr : b ≡ r [MOD Q] := Nat.mod_modEq _ _
  have hQH : Q ≤ H := Nat.pow_le_pow_right hp.pos (by omega)
  have hM : M = H*p := by
    dsimp [M,H]
    rw [← pow_succ,show 2*a-1+1=2*a by omega]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hb0 : 2*(Q+0) ≤ M := by rw [hM]; nlinarith
  have h0 := odd_block hp ha hb (dvd_zero H) hb0
  change t₀ ≡ b [MOD Q] ∧ _ at h0
  by_cases hexc : 5 ≤ p ∨ 2 ≤ a
  · have hb1 : 2*(Q+H) ≤ M := by
      rw [hM]
      rcases hexc with h | h
      · nlinarith
      · have hstep : p^(a+1) ≤ H := Nat.pow_le_pow_right hp.pos (by omega)
        rw [pow_succ] at hstep
        change Q*p ≤ H at hstep
        nlinarith
    have h1 := odd_block hp ha hb (dvd_refl H) hb1
    change t₁ ≡ b [MOD Q] ∧ _ at h1
    by_cases hbad : bad ≡ t₀ [MOD M]
    · refine ⟨t₁,h1.1.trans hr,fun _ hn => ?_,h1.2⟩
      have h₀ : t₀ < M := by dsimp [t₀]; omega
      have h₁ : t₁ < M := by dsimp [t₁]; omega
      have he : t₀ = t₁ := (hbad.symm.trans hn).eq_of_lt_of_lt h₀ h₁
      dsimp [t₀,t₁] at he
      omega
    · exact ⟨t₀,h0.1.trans hr,fun _ => hbad,h0.2⟩
  · exact ⟨t₀,h0.1.trans hr,fun h => (hexc h).elim,h0.2⟩

end SunEven

namespace SunEven

open Finset

private lemma count_carries (p k : ℕ) (hp : p.Prime) :
    (Nat.centralBinom k).factorization p =
      ((Ico 1 (Nat.log p (k+k)+1)).filter
        (fun i => p^i ≤ k%p^i + k%p^i)).card := by
  simpa only [Nat.centralBinom, two_mul] using
    (Nat.factorization_choose' (n := k) (k := k) hp (Nat.lt_succ_self _))

private lemma mod_near_end {A B k r : ℕ} (hAB : B ≤ A)
    (hr : r < B) (h : k+B ≡ r [MOD A]) : k%A = A-B+r := by
  have htarget : (A-B+r)+B ≡ r [MOD A] := by
    have eq : (A-B+r)+B = r+A := by omega
    rw [eq]
    exact Nat.ModEq.add_left r (Nat.modEq_zero_iff_dvd.mpr (dvd_refl A))
  have hcong := Nat.ModEq.add_right_cancel' B (h.trans htarget.symm)
  change k%A = (A-B+r)%A at hcong
  rwa [Nat.mod_eq_of_lt (show A-B+r<A by omega)] at hcong

/-- The factorization includes every index in any finite set of carries. -/
private lemma lower_carries {p k : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hcarry : ∀ i ∈ S, 0 < i ∧ p^i ≤ k%p^i+k%p^i) :
    S.card ≤ (Nat.centralBinom k).factorization p := by
  rw [count_carries p k hp]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hip,hc⟩ := hcarry i hi
  have hle : p^i ≤ k+k :=
    hc.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))
  have hl : i ≤ Nat.log p (k+k) := Nat.le_log_of_pow_le hp.one_lt hle
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hip,by omega⟩,hc⟩

private lemma carry_from_block {p k e i r : ℕ} (hp : p.Prime) (hi : e+1 ≤ i)
    (hr : r < p^e) (hk : k+p^e ≡ r [MOD p^i]) :
    p^i ≤ k%p^i+k%p^i := by
  have lepi : 2*p^e ≤ p^i := calc
    2*p^e ≤ p*p^e := Nat.mul_le_mul_right _ hp.two_le
    _ = p^(e+1) := by ring
    _ ≤ p^i := Nat.pow_le_pow_right hp.pos hi
  rw [mod_near_end (by omega) hr hk]
  omega

private lemma binary_window (e d r : ℕ) :
    (2^d-1)*2^e+r+2^e = 2^(e+d)+r := by
  have hp : 0 < (2:ℕ)^d := by positivity
  have he : 2^d-1+1=2^d := by omega
  calc
    (2^d-1)*2^e+r+2^e = (2^d-1+1)*2^e+r := by rw [Nat.add_mul]; omega
    _ = 2^(e+d)+r := by rw [he,pow_add,mul_comm (2^e)]

private lemma binary_block_carry {e d r i : ℕ} (hr : r < 2^e) (hl : e < i) (hi : i ≤ e+d) :
    2^i ≤ ((2^d-1)*2^e+r)%2^i + ((2^d-1)*2^e+r)%2^i := by
  apply carry_from_block (p := 2) (e := e) (by decide) (by omega) hr
  rw [binary_window]
  have hd := pow_dvd_pow (2:ℕ) hi
  simpa [add_comm] using (Nat.modEq_zero_iff_dvd.mpr hd).add_left r


/-- The block of e−1 prescribed one bits forces all but one of the binary carries.
The last comes from below the block, or from the leading one above it. -/
theorem binary_good {e k r : ℕ} (he : 0 < e)
    (hk : k ≡ r % 2^e + 2^e * (2^(e-1)-1) [MOD 2^(2*e-1)])
    (hbad : k ≠ 2^e * (2^(e-1)-1)) : 2^e ∣ Nat.centralBinom k := by
  let d := e - 1
  let a := r % 2^e
  let b := (2^d-1)*2^e
  let w := 2^(e+d)
  have hbase : k ≡ b+a [MOD w] := by
    simpa [a,b,d,w,show e+(e-1)=2*e-1 by omega,add_comm,mul_comm] using hk
  have ha : a < 2^e := Nat.mod_lt _ (by positivity)
  have heq : b+2^e=w := by simpa [b,w] using binary_window e d 0
  have hlim : b+a < w := by omega
  have hm : k % w = b+a := by
    change k % w = (b+a)%w at hbase
    simpa [Nat.mod_eq_of_lt hlim] using hbase
  let I := Ico (e+1) (e+d+1)
  have fixed (i : ℕ) (hi : i ∈ I) : 0 < i ∧ 2^i ≤ k%2^i+k%2^i := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have hz : k % 2^i = (b+a)%2^i :=
      hbase.of_dvd (pow_dvd_pow 2 (by omega : i ≤ e+d))
    rw [hz]
    exact ⟨by omega,binary_block_carry ha (by omega) (by omega)⟩
  obtain ⟨j,hj,hj0,hcj⟩ : ∃ j : ℕ, j ∉ I ∧ 0 < j ∧ 2^j ≤ k%2^j+k%2^j := by
    by_cases hlow : 0 < a
    · let j := Nat.log 2 a+1
      have hj : j ≤ e := by
        have := Nat.log_lt_of_lt_pow hlow.ne' ha
        dsimp [j]; omega
      have ha' : a < 2^j := Nat.lt_pow_succ_log_self (by decide) _
      have hd := pow_dvd_pow (2:ℕ) hj
      have hb : 2^j ∣ b := dvd_mul_of_dvd_right hd _
      have hmj := (hbase.of_dvd (pow_dvd_pow 2 (by omega : j ≤ e+d))).trans
        ((Nat.modEq_zero_iff_dvd.mpr hb).add_right a)
      change k%2^j = (0+a)%2^j at hmj
      rw [zero_add,Nat.mod_eq_of_lt ha'] at hmj
      refine ⟨j,fun h => ?_, by dsimp [j]; omega,?_⟩
      · have := (mem_Ico.mp h).1
        omega
      · rw [hmj]
        dsimp [j]
        rw [pow_succ]
        have := Nat.pow_log_le_self 2 hlow.ne'
        omega
    · have ha0 : a = 0 := by omega
      have hk' : w ≤ k := by
        by_contra! h
        rw [Nat.mod_eq_of_lt h,ha0,add_zero] at hm
        exact hbad (hm.trans (mul_comm _ _))
      have hk0 : 0 < k := lt_of_lt_of_le (by dsimp [w]; positivity) hk'
      let j := Nat.log 2 k+1
      have hj : e+d < j := by
        have := Nat.le_log_of_pow_le (by decide : 1 < 2) hk'
        dsimp [j]; omega
      refine ⟨j,fun h => ?_, by omega,?_⟩
      · have := (mem_Ico.mp h).2
        omega
      · rw [Nat.mod_eq_of_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) k)]
        dsimp [j]
        rw [pow_succ]
        have := Nat.pow_log_le_self 2 hk0.ne'
        omega
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_pos k).ne').mpr
  calc
    e = (insert j I).card := by
      rw [card_insert_of_notMem hj]
      dsimp [I]; rw [Nat.card_Ico]; dsimp [d]; omega
    _ ≤ _ := by
      apply lower_carries Nat.prime_two
      intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact ⟨hj0,hcj⟩
      · exact fixed i h

/-- Linear recurrence for evaluating the finitely many witnesses inside the kernel. -/
private def centralFast : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * (2*n+1) * centralFast n / (n+1)

private theorem centralFast_eq (n : ℕ) : centralFast n = Nat.centralBinom n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [centralFast,ih, ← Nat.succ_mul_centralBinom_succ]
    exact Nat.mul_div_cancel_left _ (by omega)

private abbrev covers (n : ℕ) := ∀ r < n, ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ n^2+6 ∧ (Nat.centralBinom k+k)%n=r

private theorem cert (n : ℕ) (w : List ℕ)
    (h : ∀ i : Fin n, let k := w.getD i 0; 1 ≤ k ∧ 2*k ≤ n^2+6 ∧ (centralFast k+k)%n=i) :
    covers n := by
  intro r hr
  exact ⟨_,by simpa only [centralFast_eq] using h ⟨r,hr⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem cover6 : covers 6 :=
  cert 6 [6, 7, 2, 1, 12, 3] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem cover12 : covers 12 :=
  cert 12 [24, 25, 4, 1, 12, 5, 6, 7, 2, 13, 16, 3] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem cover24 : covers 24 :=
  cert 24 [132, 25, 4, 1, 52, 9, 18, 7, 2, 57, 58, 11, 24, 61, 8, 15, 12, 5, 6, 19, 28, 13, 16, 3] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem cover48 : covers 48 :=
  cert 48 [168, 25, 26, 1, 76, 9, 18, 55, 2, 57, 58, 27, 48, 61, 8, 15, 88, 5, 6, 115, 28, 13, 16, 3, 132, 49, 4, 75, 52, 17, 78, 7, 56, 177, 178, 11, 24, 181, 14, 87, 12, 81, 162, 19, 40, 21, 22, 47] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem cover96 : covers 96 :=
  cert 96 [168, 481, 26, 1, 340, 53, 54, 103, 2, 57, 58, 27, 48, 133, 8, 207, 496, 41, 450, 115, 28, 165, 16, 3, 456, 97, 50, 75, 52, 17, 78, 127, 152, 177, 178, 11, 180, 229, 14, 231, 12, 89, 234, 19, 92, 33, 30, 47, 480, 25, 242, 99, 76, 9, 18, 55, 176, 105, 106, 35, 96, 61, 10, 15, 88, 5, 6, 451, 80, 13, 34, 23, 132, 49, 4, 171, 84, 29, 174, 7, 56, 225, 226, 179, 24, 181, 118, 87, 208, 81, 162, 43, 40, 21, 22, 95] (by decide +kernel)

theorem small_three {e r : ℕ} (he : 0 < e) (he6 : e < 6) (hr : r < 2^e*3) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ (2^e*3)^2+6 ∧ (Nat.centralBinom k+k)%(2^e*3)=r := by
  interval_cases e
  · exact cover6 _ hr
  · exact cover12 _ hr
  · exact cover24 _ hr
  · exact cover48 _ hr
  · exact cover96 _ hr


end SunEven

namespace SunEven

open Finset
open scoped Function

/-- The Chinese remainder theorem recombines congruences at the true prime powers of n. -/
private theorem combine_mods {n a b : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, a ≡ b [MOD p ^ n.factorization p]) : a ≡ b [MOD n] := by
  let L := n.primeFactors.toList
  let B := fun p => p ^ n.factorization p
  have co : L.Pairwise (Nat.Coprime on B) := by
    apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
    intro p hp q hq hpq
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (by simpa [L] using hp))
      (Nat.prime_of_mem_primeFactors (by simpa [L] using hq)) hpq
  have eq : (L.map B).prod = n := by
    simpa [L, B] using (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [← eq]
  exact (Nat.modEq_list_map_prod_iff co).mpr fun p hp => h p (by simpa [L] using hp)

/-- With no flexible odd prime power, the odd part is either 1 or 3. -/
private theorem exceptional_shape {n : ℕ} (hn : n ≠ 0)
    (h : ¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ (5 ≤ q ∨ 2 ≤ n.factorization q)) :
    n = 2 ^ n.factorization 2 ∨ n = 2 ^ n.factorization 2 * 3 := by
  have restrict (p : ℕ) (hp : p ∈ n.primeFactors) : p = 2 ∨ p = 3 := by
    by_contra! hn'
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hn4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hprime
    exact h ⟨p, hp, hn'.1, Or.inl (by have := hprime.two_le; omega)⟩
  have small : n.factorization 3 ≤ 1 := by
    by_contra! hh
    have hmem : 3 ∈ n.primeFactors := by
      change 3 ∈ n.factorization.support
      exact Finsupp.mem_support_iff.mpr (by omega)
    exact h ⟨3, hmem, by decide, Or.inr (by omega)⟩
  have hf : n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
      _ = ∏ p ∈ ({2, 3} : Finset ℕ), p ^ n.factorization p := by
        apply Finset.prod_subset
        · intro p hp
          simpa using restrict p hp
        · intro p _ hp
          have hzero : n.factorization p = 0 := by
            exact Finsupp.notMem_support_iff.mp hp
          simp [hzero]
      _ = _ := by simp
  by_cases h0 : n.factorization 3 = 0
  · exact Or.inl (by simpa only [h0, pow_zero, mul_one] using hf)
  · have h1 : n.factorization 3 = 1 := by omega
    exact Or.inr (by simpa only [h1, pow_one] using hf)

theorem residual_even : OMA.R_oeis_a232898_R1.H2 := by
  classical
  intro n r hn even notTwo notLargeThree _ hr
  let e := n.factorization 2
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, even.two_dvd, hn.ne'⟩
  have pos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  have he : 0 < e := pos 2 htwo
  by_cases flex : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ (5 ≤ q ∨ 2 ≤ n.factorization q)
  swap
  · rcases exceptional_shape hn.ne' flex with h | h
    · exact (notTwo ⟨e, h⟩).elim
    · have h6 : e < 6 := by
        by_contra! h6
        exact notLargeThree ⟨e, h6, h⟩
      rw [h] at hr ⊢
      exact small_three he h6 hr
  obtain ⟨q, hq, hq2, hqgood⟩ := flex
  let bad := 2^e * (2^(e-1)-1)
  let E := fun p => if p = 2 then 2*e-1 else 2*n.factorization p
  let M := fun p => p ^ E p
  have Ege (p : ℕ) : n.factorization p ≤ E p := by
    by_cases h : p = 2
    · subst p; change e ≤ _; simp [E]; omega
    · simp only [E, if_neg h]; omega
  have hM (p : ℕ) (hp : p ∈ n.primeFactors) : M p ≠ 0 :=
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hco : Set.Pairwise (n.primeFactors : Set ℕ) (Nat.Coprime on M) := by
    intro p hp p' hp' ne
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hp') ne
  have localResidue (p : ℕ) (hp : p ∈ n.primeFactors) :
      ∃ t : ℕ, t ≡ r [MOD p ^ n.factorization p] ∧
        (p=q → ¬ bad ≡ t [MOD M p]) ∧
        ∀ k : ℕ, k ≡ t [MOD M p] → k ≠ bad → p ^ n.factorization p ∣ Nat.centralBinom k := by
    by_cases h : p = 2
    · subst p
      refine ⟨r % 2^e + bad, ?_, (fun h => (hq2 h.symm).elim), ?_⟩
      · change (r % 2^e + 2^e * _) % 2^e = r % 2^e
        simp
      · intro k hk hne
        exact binary_good he (by simpa [M, E, bad] using hk) hne
    · obtain ⟨t, ht, hav, div⟩ := odd_choices (Nat.prime_of_mem_primeFactors hp) h (pos p hp) r bad
      refine ⟨t, ht, ?_, ?_⟩
      · rintro rfl
        simpa [M, E, h] using hav hqgood
      · intro k hk _
        exact div k (by simpa [M, E, h] using hk)
  choose T hT using fun p => if hp : p ∈ n.primeFactors then localResidue p hp else
    (show ∃ t : ℕ, t ≡ r [MOD p ^ n.factorization p] ∧
      (p=q → ¬ bad ≡ t [MOD M p]) ∧
      ∀ k : ℕ, k ≡ t [MOD M p] → k ≠ bad → p ^ n.factorization p ∣ Nat.centralBinom k from by
        have f : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        exact ⟨r, .refl _, (fun h => (hp (h ▸ hq)).elim), by simp [f]⟩)
  let c := Nat.chineseRemainderOfFinset T M n.primeFactors hM hco
  let k := c.val
  have hk (p : ℕ) (hp : p ∈ n.primeFactors) : k ≡ T p [MOD M p] := c.prop p hp
  have havoid : k ≠ bad := by
    intro H
    apply (hT q).2.1 rfl
    exact H ▸ hk q hq
  have hdiv (p : ℕ) (hp : p ∈ n.primeFactors) : p ^ n.factorization p ∣ Nat.centralBinom k :=
    (hT p).2.2 k (hk p hp) havoid
  have hbound : 2 * (∏ p ∈ n.primeFactors, M p) = n^2 := by
    let S := n.primeFactors.erase 2
    have hnon (p : ℕ) (hp : p ∈ S) : p ≠ 2 := (mem_erase.mp hp).1
    have twoM : 2 * M 2 = (2^e)^2 := by
      have hx : 2*e-1+1=2*e := by omega
      change 2*2^(E 2) = _
      rw [show E 2 = 2*e-1 by simp [E], Nat.mul_comm, ← pow_succ, hx, mul_comm 2 e, pow_mul]
    have product : (∏ p ∈ S, M p) = (∏ p ∈ S, p ^ n.factorization p)^2 := by
      rw [← Finset.prod_pow]
      apply prod_congr rfl
      intro p hp
      simp only [M, E, if_neg (hnon p hp), mul_comm 2 _, pow_mul]
    have complete : 2^e * (∏ p ∈ S, p ^ n.factorization p) = n := by
      exact (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) htwo).trans
        (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    rw [← Finset.mul_prod_erase _ M htwo, ← mul_assoc, twoM]
    change (2^e)^2 * (∏ p ∈ S, M p) = _
    rw [product, ← mul_pow, complete]
  have hkbound : k < ∏ p ∈ n.primeFactors, M p := Nat.chineseRemainderOfFinset_lt_prod T M hM hco
  have hpos : 0 < k := by
    have d := hdiv 2 htwo
    have gt : 1 < 2^e := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) he.ne'
    by_contra! hk0
    have z : k = 0 := by omega
    rw [z] at d
    have le := Nat.le_of_dvd (by decide : 0 < Nat.centralBinom 0) d
    change 2^e ≤ 1 at le
    omega
  refine ⟨k, hpos, by omega, ?_⟩
  have finalCong : Nat.centralBinom k + k ≡ r [MOD n] := by
    apply combine_mods hn.ne'
    intro p hp
    have hk' := ((hk p hp).of_dvd (pow_dvd_pow p (Ege p))).trans (hT p).1
    have zero : Nat.centralBinom k ≡ 0 [MOD p ^ n.factorization p] :=
      Nat.modEq_zero_iff_dvd.mpr (hdiv p hp)
    simpa using zero.add hk'
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using finalCong

end SunEven

theorem OMA.solution : OMA.R_oeis_a232898_R1.H2 := SunEven.residual_even
