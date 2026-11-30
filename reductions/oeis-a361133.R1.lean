import OMAStatements.S_oeis_a361133
import Mathlib

/-!
# Prime terms in the greedy sequence A361133

Source: https://oeis.org/A361133 (David James Sycamore).

Every prime occurs as a term, and the prime terms occur in increasing order.
Each chosen term is the least unused positive multiple of an earlier prime divisor,
including in the common-divisor fallback. A newly introduced prime r must therefore
occur first in a product p*r with the prime p responsible for that step. Smaller
primes have already appeared as divisors, and the next term must be r itself.
If a prime r were permanently absent, the fresh candidate p*r would bound every
subsequent value by r^2, contradicting injectivity.

If an arbitrarily large pure power of p occurs, all positive multiples of p occur:
only p can have triggered that power, so every smaller multiple was already used.
The two remaining hypotheses concern powers of two and powers of each odd prime.
-/

namespace PrimeComb

open OMA.S_oeis_a361133

theorem exists_walk : ∃ a : ℕ → ℕ, a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
    (∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ (∀ k < n + 3, a k ≠ v) ∧
      AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))) ∧
    (∀ n, 0 < a n) ∧ Function.Injective a := by
  classical
  let step : (n : ℕ) → ((k : ℕ) → k < n → ℕ) → ℕ
    | 0, _ => 1
    | 1, _ => 2
    | 2, _ => 3
    | n+3, prev => sInf {v : ℕ | 0 < v ∧ (∀ k (hk : k < n+3), prev k hk ≠ v) ∧
        AllowedByDivisibility (prev n (by omega)) (prev (n+1) (by omega)) (prev (n+2) (by omega)) v}
  let walk := fun n : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) n step
  have hw (n : ℕ) : walk n = step n (fun k _ => walk k) := Nat.strongRecOn_eq step n
  have hw0 : walk 0 = 1 := hw 0
  have hw1 : walk 1 = 2 := hw 1
  have hw2 : walk 2 = 3 := hw 2
  have hw3 (n : ℕ) : walk (n+3) = sInf {v : ℕ | 0 < v ∧ (∀ k < n+3, walk k ≠ v) ∧
        AllowedByDivisibility (walk n) (walk (n+1)) (walk (n+2)) v} := hw (n+3)
  have available {h i j : ℕ} (hh : 0 < h) (hi : 1 < i) (hj : 0 < j) (b : ℕ) :
      ∃ v, b < v ∧ AllowedByDivisibility h i j v := by
    classical
    let S := {q : ℕ | InPrimeDifference h j q}
    by_cases hs : S.Nonempty
    · have hb : BddAbove S := by
        refine ⟨max h j, ?_⟩
        intro q hq
        obtain ⟨_,h1|h2⟩ := hq
        · exact (Nat.le_of_dvd hh h1.1).trans (le_max_left _ _)
        · exact (Nat.le_of_dvd hj h2.1).trans (le_max_right _ _)
      let p := sSup S
      have hg : IsGreatest S p := ⟨Nat.sSup_mem hs hb, fun _ hq => le_csSup hb hq⟩
      have hp : p.Prime := hg.1.1
      exact ⟨p*(b+1), lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_mul_of_pos_left _ hp.pos),
        Or.inl ⟨p,hg,dvd_mul_right _ _⟩⟩
    · refine ⟨i*(b+1), lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_mul_of_pos_left _ (by omega)),
        Or.inr ⟨fun q hq => hs ⟨q,hq⟩,?_⟩⟩
      simpa using hi
  have least_of_pos (n : ℕ) (hh : 0 < walk n) (hi : 1 < walk (n+1))
      (hj : 0 < walk (n+2)) :
      IsLeast {v : ℕ | 0 < v ∧ (∀ k < n+3, walk k ≠ v) ∧
        AllowedByDivisibility (walk n) (walk (n+1)) (walk (n+2)) v} (walk (n+3)) := by
    let b := (Finset.range (n+3)).sup walk
    obtain ⟨v,hv,hok⟩ := available hh hi hj b
    have hf (k : ℕ) (hk : k < n+3) : walk k ≠ v :=
      ne_of_lt ((Finset.le_sup (f := walk) (Finset.mem_range.mpr hk)).trans_lt hv)
    rw [hw3]
    let S := {z : ℕ | 0 < z ∧ (∀ k < n+3, walk k ≠ z) ∧
        AllowedByDivisibility (walk n) (walk (n+1)) (walk (n+2)) z}
    change IsLeast S (sInf S)
    have hn : S.Nonempty := ⟨v,Nat.zero_lt_of_lt hv,hf,hok⟩
    exact isLeast_csInf hn
  have positive_aux (n : ℕ) : 0 < walk n ∧ (0 < n → 1 < walk n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp [hw0]
      | 1 => simp [hw1]
      | 2 => simp [hw2]
      | n+3 =>
        have hn := least_of_pos n (ih n (by omega)).1 ((ih (n+1) (by omega)).2 (by omega))
          (ih (n+2) (by omega)).1
        have hne := hn.1.2.1 0 (by omega)
        rw [hw0] at hne
        have hp := hn.1.1
        exact ⟨hp,fun _ => by omega⟩
  have hg (n) := least_of_pos n (positive_aux n).1 ((positive_aux (n+1)).2 (by omega))
    (positive_aux (n+2)).1
  have fresh (k j : ℕ) (hk : k < j) : walk k ≠ walk j := by
    match j with
    | 0 => omega
    | 1 =>
      have hk0 : k = 0 := by omega
      subst k
      simp [hw0,hw1]
    | 2 => interval_cases k <;> simp [hw0,hw1,hw2]
    | n+3 => exact (hg n).1.2.1 k hk
  refine ⟨walk,hw0,hw1,hw2,hg,fun n => (positive_aux n).1,?_⟩
  intro i j hij
  rcases lt_trichotomy i j with h|h|h
  · exact (fresh i j h hij).elim
  · exact h
  · exact (fresh j i h hij.symm).elim

end PrimeComb

namespace PrimeComb
open OMA.S_oeis_a361133

section
variable {a : ℕ → ℕ}
variable (a0 : a 0 = 1) (a1 : a 1 = 2) (a2 : a 2 = 3)
variable (walk : ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ (∀ k < n + 3, a k ≠ v) ∧
    AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3)))
variable (pos : ∀ n, 0 < a n) (inj : Function.Injective a)

include walk in
theorem prime_trigger (n : ℕ) : ∃ p : ℕ, p.Prime ∧ (∃ i < n+3, p ∣ a i) ∧ p ∣ a (n+3) ∧
    ∀ u : ℕ, 0 < u → (∀ k < n+3, a k ≠ u) → p ∣ u → a (n+3) ≤ u := by
  obtain ⟨_, _, h⟩ := (walk n).1
  rcases h with ⟨p,hp,hd⟩ | ⟨h0,hg⟩
  · obtain ⟨hpr, hdiff⟩ := hp.1
    refine ⟨p, hpr, ?_, hd, ?_⟩
    · rcases hdiff with h | h
      · exact ⟨n, by omega, h.1⟩
      · exact ⟨n + 2, by omega, h.1⟩
    · intro u hu hf hpu
      exact (walk n).2 ⟨hu,hf, Or.inl ⟨p,hp,hpu⟩⟩
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show (a (n+3)).gcd (a (n+1)) ≠ 1 by omega)
    have hi := hd.trans (Nat.gcd_dvd_right (a (n+3)) (a (n+1)))
    refine ⟨p,hp,⟨n+1, by omega,hi⟩,hd.trans (Nat.gcd_dvd_left _ _),?_⟩
    intro u hu hf hpu
    have hg' : 0 < u.gcd (a (n+1)) := Nat.gcd_pos_of_pos_left _ hu
    exact (walk n).2 ⟨hu,hf,Or.inr ⟨h0, hp.one_lt.trans_le (Nat.le_of_dvd hg' (Nat.dvd_gcd hpu hi))⟩⟩

include walk pos in
theorem intro_product {n r : ℕ} (hr : r.Prime) (hdiv : r ∣ a (n+3))
    (fresh : ∀ j < n+3, ¬ r ∣ a j) :
    ∃ p : ℕ, p.Prime ∧ (∃ j < n+3, p ∣ a j) ∧ a (n+3) = p*r ∧
      ∀ s : ℕ, s.Prime → s < r → ∃ i < n+3, s ∣ a i := by
  obtain ⟨p,hp,⟨j,hj,hj'⟩,hpa,hmin⟩ := prime_trigger walk n
  have hpr : p ≠ r := by rintro rfl; exact fresh j hj hj'
  have hprod : p*r ∣ a (n+3) := (Nat.coprime_primes hp hr).2 hpr |>.mul_dvd_of_dvd_of_dvd hpa hdiv
  have candidate (s : ℕ) (hs : s.Prime) (hs' : ∀ i < n+3, ¬s ∣ a i) : a (n+3) ≤ p*s := by
    apply hmin _ (Nat.mul_pos hp.pos hs.pos) _ (dvd_mul_right _ _)
    intro i hi heq
    exact hs' i hi (heq ▸ dvd_mul_left _ _)
  have eq := le_antisymm (candidate r hr fresh) (Nat.le_of_dvd (pos _) hprod)
  refine ⟨p,hp,⟨j,hj,hj'⟩,eq,?_⟩
  intro s hs hsr
  by_contra! h
  have hle := candidate s hs h
  rw [eq] at hle
  have hlt := Nat.mul_lt_mul_of_pos_left hsr hp.pos
  omega

include a0 a1 a2 walk pos in
theorem smaller_before_first {n r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hsr : s < r)
    (hdiv : r ∣ a n) (fresh : ∀ i < n, ¬r ∣ a i) : ∃ i < n, s ∣ a i := by
  rcases n with _|n
  · rw [a0] at hdiv
    exact (hr.not_dvd_one hdiv).elim
  rcases n with _|n
  · rw [a1] at hdiv
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    have := hs.two_le
    omega
  rcases n with _|n
  · rw [a2] at hdiv
    have := Nat.le_of_dvd (by decide : 0 < 3) hdiv
    have := hs.two_le
    have he : s = 2 := by omega
    exact ⟨1,by decide, by rw [he,a1]⟩
  exact (intro_product walk pos hr hdiv fresh).choose_spec.2.2.2 s hs hsr

-- Seeing a larger prime forces every smaller prime to have appeared earlier.
include a0 a1 a2 walk pos in
theorem smaller_seen {r s j : ℕ} (hr : r.Prime) (hs : s.Prime) (hsr : s < r) (hdiv : r ∣ a j) :
    ∃ i < j, s ∣ a i := by
  classical
  have h : ∃ i, r ∣ a i := ⟨j,hdiv⟩
  have hf : ∀ i < Nat.find h, ¬r ∣ a i := fun i hi => Nat.find_min h hi
  obtain ⟨i,hi,hd⟩ := smaller_before_first a0 a1 a2 walk pos hr hs hsr (Nat.find_spec h) hf
  exact ⟨i,hi.trans_le (Nat.find_min' h hdiv),hd⟩

include a0 a1 a2 walk pos in
theorem first_singleton {r n : ℕ} (hr : r.Prime) (hd : r ∣ a n)
    (fresh : ∀ i < n, ¬r ∣ a i) : ∃ j, n ≤ j ∧ j ≤ n+1 ∧ a j = r := by
  rcases n with _|n
  · rw [a0] at hd
    exact (hr.not_dvd_one hd).elim
  rcases n with _|n
  · rw [a1] at hd
    exact ⟨1, le_rfl, by decide, a1.trans ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd).symm⟩
  rcases n with _|n
  · rw [a2] at hd
    exact ⟨2, le_rfl, by decide, a2.trans ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hd).symm⟩
  obtain ⟨p,hp,_,heq,_⟩ := intro_product walk pos hr hd fresh
  have hrmem : InPrimeDifference (a (n+1)) (a (n+3)) r :=
    ⟨hr,Or.inr ⟨hd,fresh (n+1) (by omega)⟩⟩
  have greatest : IsGreatest {q | InPrimeDifference (a (n+1)) (a (n+3)) q} r := by
    refine ⟨hrmem,?_⟩
    intro q hq
    obtain ⟨hqp,hq⟩ := hq
    by_contra! hrq
    rcases hq with h | h
    · obtain ⟨i,hi,hi'⟩ := smaller_seen a0 a1 a2 walk pos hqp hr hrq h.1
      exact fresh i (by omega) hi'
    · obtain ⟨i,hi,hi'⟩ := smaller_seen a0 a1 a2 walk pos hqp hr hrq h.1
      exact fresh i hi hi'
  have unused : ∀ k < n+4, a k ≠ r := by
    intro k hk he
    rcases lt_or_ge k (n+3) with h | h
    · exact fresh k h (he ▸ dvd_refl r)
    · have hk' : k = n+3 := by omega
      rw [hk',heq] at he
      have := Nat.mul_lt_mul_of_pos_right hp.one_lt hr.pos
      simp at this
      omega
  have le' : a (n+4) ≤ r :=
    (walk (n+1)).2 ⟨hr.pos,unused, Or.inl ⟨r,greatest,dvd_refl r⟩⟩
  obtain ⟨_,_,ha⟩ := (walk (n+1)).1
  have rd : r ∣ a (n+4) := by
    rcases ha with ⟨q,hq,hq'⟩|⟨hn,_⟩
    · simpa [hq.unique greatest] using hq'
    · exact (hn r hrmem).elim
  exact ⟨n+4,by omega,by omega,le_antisymm le' (Nat.le_of_dvd (pos _) rd)⟩

include a0 a1 a2 walk pos inj in
theorem all_primes_occur (r : ℕ) (hr : r.Prime) : ∃ i, a i = r := by
  classical
  have appears : ∃ i, r ∣ a i := by
    by_contra! never
    have bound (n : ℕ) : a (n+3) ≤ r*r := by
      obtain ⟨p,hp,⟨j,_,hpd⟩,_,cand⟩ := prime_trigger walk n
      have hpr : p ≤ r := by
        by_contra! h
        obtain ⟨i,_,hi⟩ := smaller_seen a0 a1 a2 walk pos hp hr h hpd
        exact never _ hi
      apply le_trans (cand (p*r) (Nat.mul_pos hp.pos hr.pos) ?_ (dvd_mul_right _ _))
      · exact Nat.mul_le_mul_right r hpr
      · intro k _ he
        exact never k (he ▸ dvd_mul_left _ _)
    have eventually := (Filter.tendsto_atTop.1 inj.nat_tendsto_atTop) (r*r+1)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 eventually
    have := hN (N+3) (by omega)
    have := bound N
    omega
  obtain ⟨j,_,_,hj⟩ := first_singleton a0 a1 a2 walk pos hr (Nat.find_spec appears)
    (fun i hi => Nat.find_min appears hi)
  exact ⟨j,hj⟩

include a0 a1 a2 walk pos inj in
theorem prime_terms_increase {i j : ℕ} (hij : i < j) (hi : (a i).Prime) (hj : (a j).Prime) :
    a i < a j := by
  classical
  by_contra! h
  have hji : a j < a i := lt_of_le_of_ne h (fun e => (Nat.ne_of_lt hij) (inj e).symm)
  obtain ⟨k,hk,hkd⟩ := smaller_seen a0 a1 a2 walk pos hi hj hji (dvd_refl (a i))
  have h : ∃ k, a j ∣ a k := ⟨k,hkd⟩
  have hm := Nat.find_min' h hkd
  obtain ⟨s,_,hs,hs'⟩ := first_singleton a0 a1 a2 walk pos hj (Nat.find_spec h)
    (fun i h' => Nat.find_min h h')
  have eq := inj hs'
  omega

end
end PrimeComb

namespace PrimeComb
open OMA.S_oeis_a361133

/-- Once a pure power of p larger than m appears, every positive multiple of p
up to m has already appeared. Only p can have triggered that pure power. -/
theorem all_multiples_of_unbounded_prime_powers {a : ℕ → ℕ}
    (a0 : a 0 = 1) (a1 : a 1 = 2) (a2 : a 2 = 3)
    (walk : ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ (∀ k < n+3, a k ≠ v) ∧
      AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3)))
    {p : ℕ} (hp : p.Prime)
    (powers : ∀ bound : ℕ, ∃ i e : ℕ, bound < p ^ e ∧ a i = p ^ e)
    {m : ℕ} (hm : 0 < m) (hpm : p ∣ m) : ∃ i, a i = m := by
  obtain ⟨i,e,big,hi⟩ := powers (m+3)
  have hi3 : 3 ≤ i := by
    by_contra! small
    interval_cases i <;> omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi3
  obtain ⟨q,hq,_,divides,minimum⟩ := prime_trigger walk j
  rw [hi] at divides
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow divides)
  by_contra! absent
  have le := minimum m hm (fun k _ => absent k) (hqp ▸ hpm)
  omega

end PrimeComb

namespace OMA.R_oeis_a361133_R1

open OMA.S_oeis_a361133

/-- Powers of two of arbitrarily large size occur. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 2 → a 2 = 3 →
    (∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ (∀ k < n+3, a k ≠ v) ∧
      AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))) →
    ∀ bound : ℕ, ∃ i e : ℕ, bound < 2^e ∧ a i = 2^e

/-- For each odd prime, powers of arbitrarily large size occur. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 2 → a 2 = 3 →
    (∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ (∀ k < n+3, a k ≠ v) ∧
      AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))) →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ bound : ℕ, ∃ i e : ℕ, bound < p^e ∧ a i = p^e

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361133.main := by
  intro h1 h2
  obtain ⟨a,a0,a1,a2,walk,pos,inj⟩ := PrimeComb.exists_walk
  refine ⟨a,a0,a1,a2,walk,⟨fun n _ => pos n,inj.injOn,?_⟩,?_⟩
  · intro m hm
    have hm' : 0 < m := hm
    have occurs : ∃ i, a i = m := by
      by_cases h : m = 1
      · exact ⟨0,a0.trans h.symm⟩
      obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd h
      apply PrimeComb.all_multiples_of_unbounded_prime_powers a0 a1 a2 walk hp _ hm' hpm
      by_cases htwo : p = 2
      · subst p
        exact h1 a a0 a1 a2 walk
      · exact h2 a a0 a1 a2 walk p hp htwo
    obtain ⟨i,hi⟩ := occurs
    exact ⟨i,Set.mem_univ _,hi⟩
  · intro i j hij hi hj
    exact PrimeComb.prime_terms_increase a0 a1 a2 walk pos inj hij hi hj

end OMA.R_oeis_a361133_R1
