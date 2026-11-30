import Mathlib.NumberTheory.Bertrand
import OMAStatements.S_oeis_a361133
import Mathlib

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


namespace PrimeComb.Three
open OMA.S_oeis_a361133

structure Walk (a : ℕ → ℕ) : Prop where
  a0 : a 0 = 1
  a1 : a 1 = 2
  a2 : a 2 = 3
  rule : ∀ n, IsLeast {v : ℕ | 0 < v ∧ (∀ k < n+3, a k ≠ v) ∧
    AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))
  pos : ∀ n, 0 < a n
  inj : Function.Injective a

structure Block (a : ℕ → ℕ) (i r q : ℕ) : Prop where
  three_le : 3 ≤ i
  hr : r.Prime
  hq : q.Prime
  r_lt : r < q
  q_large : 3 < q
  start : a i = r*q
  fresh : ∀ k < i, ¬q ∣ a k

def Unused (a : ℕ → ℕ) (i v : ℕ) := ∀ k < i, a k ≠ v

def Forces (a : ℕ → ℕ) (i p : ℕ) :=
  p ∣ a i ∧ ∀ v, 0 < v → Unused a i v → p ∣ v → a i ≤ v

variable {a : ℕ → ℕ} (w : Walk a)

include w in
private theorem force {i p : ℕ} (hi : 3 ≤ i)
    (h : IsGreatest {t | InPrimeDifference (a (i-3)) (a (i-1)) t} p) : Forces a i p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [Nat.add_sub_cancel] at h
  have h' : IsGreatest {t | InPrimeDifference (a n) (a (n+2)) t} p := by
    simpa only [show n+3-1=n+2 by omega] using h
  obtain ⟨_,_,H⟩ := (w.rule n).1
  refine ⟨?_, fun v hv hu hd => (w.rule n).2 ⟨hv,hu,Or.inl ⟨p,h',hd⟩⟩⟩
  rcases H with ⟨s,hs,hd⟩ | ⟨he,_⟩
  · exact hs.unique h' ▸ hd
  · exact (he p h'.1).elim

private theorem uniqueLargest_right {h j p : ℕ} (hp : p.Prime) (hd : p ∣ j) (hf : ¬p ∣ h)
    (hsmall : ∀ t, t.Prime → t ∣ h → t ≤ p) (jsmall : ∀ t, t.Prime → t ∣ j → t ≤ p) :
    IsGreatest {t | InPrimeDifference h j t} p := by
  refine ⟨⟨hp,Or.inr ⟨hd,hf⟩⟩,?_⟩
  intro t ht
  rcases ht with ⟨ht,hd|hd⟩
  · exact hsmall t ht hd.1
  · exact jsmall t ht hd.1

private theorem uniqueLargest_left {h j p : ℕ} (hp : p.Prime) (hd : p ∣ h) (hf : ¬p ∣ j)
    (hsmall : ∀ t, t.Prime → t ∣ h → t ≤ p) (jsmall : ∀ t, t.Prime → t ∣ j → t ≤ p) :
    IsGreatest {t | InPrimeDifference h j t} p := by
  refine ⟨⟨hp,Or.inl ⟨hd,hf⟩⟩,?_⟩
  intro t ht
  rcases ht with ⟨ht,hd|hd⟩
  · exact hsmall t ht hd.1
  · exact jsmall t ht hd.1

private theorem twoPrimes {u v t : ℕ} (hu : u.Prime) (hv : v.Prime) (ht : t.Prime) :
    t ∣ u*v ↔ t = u ∨ t = v := by
  rw [ht.dvd_mul, Nat.prime_dvd_prime_iff_eq ht hu, Nat.prime_dvd_prime_iff_eq ht hv]

private theorem swap_product {u v q : ℕ} (hu : u.Prime) (hv : v.Prime) (hq : q.Prime)
    (huv : u ≠ v) (huq : u ≠ q) (hvq : v ≠ q) :
    IsGreatest {t | InPrimeDifference (u*q) (v*q) t} (max u v) := by
  have equiv (t) : InPrimeDifference (u*q) (v*q) t ↔ t = u ∨ t = v := by
    unfold InPrimeDifference
    constructor
    · rintro ⟨ht,hd⟩
      simp only [twoPrimes hu hq ht, twoPrimes hv hq ht] at hd
      aesop
    · rintro (rfl|rfl)
      · exact ⟨hu,Or.inl ⟨dvd_mul_right _ _,fun h => ((twoPrimes hv hq hu).mp h).elim huv huq⟩⟩
      · exact ⟨hv,Or.inr ⟨dvd_mul_right _ _,fun h => ((twoPrimes hu hq hv).mp h).elim (Ne.symm huv) hvq⟩⟩
  refine ⟨(equiv _).2 (by rcases le_total u v with h|h <;> simp [h]),?_⟩
  intro t ht
  rcases (equiv t).1 ht with rfl|rfl <;> simp

include w in
private theorem select_multiple {i p k : ℕ} (F : Forces a i p) (hp : 0 < p) (hk : 0 < k)
    (unused : Unused a i (k*p)) (smaller : ∀ t, 0 < t → t < k → ∃ j < i, a j = t*p) :
    a i = k*p := by
  have up := F.2 _ (Nat.mul_pos hk hp) unused (dvd_mul_left _ _)
  obtain ⟨t, ht⟩ := F.1
  rw [mul_comm] at ht
  have ht0 : 0 < t := by by_contra! h; have := w.pos i; simp_all
  have htk : t ≤ k := (Nat.mul_le_mul_right_iff hp).mp (ht ▸ up)
  obtain h|h := lt_or_eq_of_le htk
  · obtain ⟨j,hj,hj'⟩ := smaller t ht0 h
    exact False.elim (hj.ne (w.inj (hj'.trans ht.symm)))
  · simpa [h] using ht

include w in
private theorem beforeSmall {i r q k t : ℕ} (b : Block a i r q) (hk : k < i)
    (ht : t.Prime) (hd : t ∣ a k) : t < q := by
  rcases lt_trichotomy t q with h|rfl|h
  · exact h
  · exact (b.fresh k hk hd).elim
  · obtain ⟨j,hj,hd'⟩ := smaller_seen w.a0 w.a1 w.a2 w.rule w.pos ht b.hq h hd
    exact (b.fresh j (hj.trans hk) hd').elim

include w in
private theorem first_two {i r q : ℕ} (b : Block a i r q) : a (i+1) = q ∧
    Forces a (i+2) q := by
  have hi := b.three_le
  obtain ⟨j,hj,hu,ha⟩ := first_singleton w.a0 w.a1 w.a2 w.rule w.pos b.hq
    (b.start ▸ dvd_mul_left _ _) b.fresh
  have ne : a i ≠ q := by
    rw [b.start]; exact ne_of_gt (by simpa using Nat.mul_lt_mul_of_pos_right b.hr.one_lt b.hq.pos)
  have eq : j = i+1 := by by_contra! h; exact ne ((show j=i by omega) ▸ ha)
  have one : a (i+1) = q := eq ▸ ha
  refine ⟨one,force w (by omega) ?_⟩
  rw [show i+2-3=i-1 by omega,show i+2-1=i+1 by omega,one]
  exact uniqueLargest_right b.hq (dvd_refl _) (b.fresh _ (by omega))
    (fun _ ht hd => (beforeSmall w b (by omega) ht hd).le)
    (fun _ ht hd => (Nat.prime_dvd_prime_iff_eq ht b.hq).mp hd |>.le)

include w in
private theorem opening {i r q s : ℕ} (b : Block a i r q)
    (hs : s = if r = 2 then 3 else 2) : a (i+1) = q ∧ a (i+2) = s*q ∧
    Forces a (i+3) (max r s) := by
  obtain ⟨one,F⟩ := first_two w b
  have hr := b.hr.two_le
  have hq := b.q_large
  have hp := b.hq.pos
  have sP : s.Prime := by split at hs <;> subst s <;> decide
  have sr : s ≠ r := by split at hs <;> omega
  have sg : s < q := by split at hs <;> omega
  have two : a (i+2) = s*q := by
    apply select_multiple w F hp sP.pos
    · intro k hk he
      rcases lt_or_ge k i with h|h
      · exact b.fresh k h (he ▸ dvd_mul_left _ _)
      · have eq : k=i ∨ k=i+1 := by omega
        rcases eq with rfl|rfl
        · exact sr ((Nat.mul_right_cancel hp (b.start.symm.trans he)).symm)
        · rw [one] at he
          exact (ne_of_lt (by simpa using Nat.mul_lt_mul_of_pos_right sP.one_lt hp)) he
    · intro t ht htt
      by_cases h : t=1
      · exact ⟨i+1,by omega,by simpa [h] using one⟩
      · have ht2 : t=r := by split at hs <;> omega
        exact ⟨i,by omega,ht2 ▸ b.start⟩
  refine ⟨one,two,force w (by omega) ?_⟩
  rw [Nat.add_sub_cancel,show i+3-1=i+2 by omega,b.start,two]
  exact swap_product b.hr sP b.hq sr.symm b.r_lt.ne sg.ne

include w in
private theorem large_opening {i r q : ℕ} (b : Block a i r q) (hr3 : 3 < r) :
    a (i+1) = q ∧ a (i+2) = 2*q ∧ Forces a (i+3) r := by
  simpa [show r ≠ 2 by omega, max_eq_left (show 2 ≤ r by omega)] using
    (opening w (s := 2) b (by simp [show r ≠ 2 by omega]))

include w in
private theorem largePrefix {i r q k t : ℕ} (b : Block a i r q) (hr3 : 3 < r)
    (hk : k < i+3) (ht : t.Prime) (hd : t ∣ a k) : t ≤ q := by
  obtain ⟨h1,h2,_⟩ := large_opening w b hr3
  obtain h|h := lt_or_ge k i
  · exact (beforeSmall w b h ht hd).le
  have eq : k=i ∨ k=i+1 ∨ k=i+2 := by omega
  rcases eq with rfl|rfl|rfl
  · rw [b.start,twoPrimes b.hr b.hq ht] at hd
    rcases hd with rfl|rfl
    · exact b.r_lt.le
    · exact le_rfl
  · rw [h1] at hd
    exact ((Nat.prime_dvd_prime_iff_eq ht b.hq).mp hd).le
  · rw [h2,twoPrimes Nat.prime_two b.hq ht] at hd
    have := b.q_large
    omega

include w in
private theorem X_no_q {i r q : ℕ} (b : Block a i r q) (hr3 : 3 < r) : ¬q ∣ a (i+3) := by
  obtain ⟨_,_,F⟩ := large_opening w b hr3
  obtain ⟨Q,hQ,hQq,h2Q⟩ := Nat.bertrand q b.hq.ne_zero
  have hstrict : Q < 2*q := h2Q.lt_of_ne (by
    rintro rfl
    obtain h|h := Nat.prime_mul_iff.mp hQ
    all_goals have := b.hq.one_lt; omega)
  have bound := F.2 (r*Q) (Nat.mul_pos b.hr.pos hQ.pos) (by
    intro k hk he
    exact hQq.not_ge (largePrefix w b hr3 hk hQ (he ▸ dvd_mul_left _ _))) (dvd_mul_right _ _)
  intro hq
  have hprod := ((Nat.coprime_primes b.hr b.hq).2 b.r_lt.ne).mul_dvd_of_dvd_of_dvd F.1 hq
  obtain ⟨c,hc⟩ := hprod
  have hlt : a (i+3) < (r*q)*2 := by
    apply lt_of_le_of_lt bound
    calc r*Q < r*(2*q) := Nat.mul_lt_mul_of_pos_left hstrict b.hr.pos
         _ = (r*q)*2 := by ring
  have hprodpos := Nat.mul_pos b.hr.pos b.hq.pos
  rw [hc] at hlt
  have hc2 := (Nat.mul_lt_mul_left hprodpos).mp hlt
  interval_cases c
  · have := w.pos (i+3); simp_all
  · simp only [mul_one] at hc
    have := w.inj (hc.trans b.start.symm); omega

include w in
private theorem endpoint {i r q : ℕ} (b : Block a i r q) (hr3 : 3 < r)
    (small : ∀ t, t.Prime → t ∣ a (i+3) → t ≤ q) : Forces a (i+5) 3 := by
  obtain ⟨h1,h2,_⟩ := large_opening w b hr3
  have hd := X_no_q w b hr3
  have F : Forces a (i+4) q := by
    apply force w (by omega)
    rw [show i+4-3=i+1 by omega,show i+4-1=i+3 by omega,h1]
    exact uniqueLargest_left b.hq (dvd_refl _) hd
      (fun _ ht h => ((Nat.prime_dvd_prime_iff_eq ht b.hq).mp h).le) small
  have h3 : a (i+4) = 3*q := by
    apply select_multiple w F b.hq.pos (by decide)
    · intro k hk he
      rcases lt_or_ge k i with hi|hi
      · exact b.fresh _ hi (he ▸ dvd_mul_left _ _)
      have eq : k=i ∨ k=i+1 ∨ k=i+2 ∨ k=i+3 := by omega
      have := b.hq.pos
      rcases eq with rfl|rfl|rfl|rfl
      · exact hr3.ne ((Nat.mul_right_cancel b.hq.pos (b.start.symm.trans he)).symm)
      · rw [h1] at he; omega
      · rw [h2] at he; omega
      · exact hd (he ▸ dvd_mul_left _ _)
    · intro t ht hlt
      interval_cases t
      · exact ⟨i+1,by omega,by simpa using h1⟩
      · exact ⟨i+2,by omega,h2⟩
  apply force w (by omega)
  rw [show i+5-3=i+2 by omega,show i+5-1=i+4 by omega,h2,h3]
  have := b.q_large
  exact swap_product Nat.prime_two Nat.prime_three b.hq (by decide) (by omega) (by omega)

include w in
private theorem large_alternative {i r q : ℕ} (b : Block a i r q) (hr3 : 3 < r) :
    Forces a (i+5) 3 ∨ ∃ Q, q < Q ∧ Block a (i+3) r Q := by
  by_cases h : ∀ t, t.Prime → t ∣ a (i+3) → t ≤ q
  · exact Or.inl (endpoint w b hr3 h)
  push Not at h
  obtain ⟨Q,hQ,hd,lt⟩ := h
  have fresh : ∀ k < i+3, ¬ Q ∣ a k := fun k hk h => lt.not_ge (largePrefix w b hr3 hk hQ h)
  obtain ⟨_,_,F⟩ := large_opening w b hr3
  have rpQ : r*Q ∣ a (i+3) := ((Nat.coprime_primes b.hr hQ).2 (b.r_lt.trans lt).ne).mul_dvd_of_dvd_of_dvd F.1 hd
  have bound := F.2 (r*Q) (Nat.mul_pos b.hr.pos hQ.pos)
    (fun k hk he => fresh k hk (he ▸ dvd_mul_left _ _)) (dvd_mul_right _ _)
  exact Or.inr ⟨Q,lt,by exact ⟨by omega,b.hr,hQ,b.r_lt.trans lt,b.q_large.trans lt,
    le_antisymm bound (Nat.le_of_dvd (w.pos _) rpQ),fresh⟩⟩

include w in
private theorem large_terminates {r e : ℕ} (hr3 : 3 < r) {i q : ℕ} (b : Block a i r q)
    (hu : Unused a i (r^(e+1))) : ∃ j ≥ i, Forces a j 3 := by
  have hp : 0 < r := b.hr.pos
  have nondiv : ¬q ∣ r^(e+1) := fun h => b.r_lt.ne ((Nat.prime_dvd_prime_iff_eq b.hq b.hr).mp
    (b.hq.dvd_of_dvd_pow h)).symm
  obtain ⟨h1,h2,F⟩ := large_opening w b hr3
  have still : Unused a (i+3) (r^(e+1)) := by
    intro k hk he
    rcases lt_or_ge k i with h|h
    · exact hu k h he
    have eq : k=i ∨ k=i+1 ∨ k=i+2 := by omega
    apply nondiv
    rw [← he]
    rcases eq with rfl|rfl|rfl
    · rw [b.start]; exact dvd_mul_left _ _
    · rw [h1]
    · rw [h2]; exact dvd_mul_left _ _
  rcases large_alternative w b hr3 with ending|⟨Q,hlt,next⟩
  · exact ⟨i+5,by omega,ending⟩
  · have bound := F.2 _ (pow_pos hp _) still (by simp [pow_succ])
    have Qle : Q ≤ r^(e+1) := (Nat.le_of_dvd (w.pos (i+3)) (next.start ▸ dvd_mul_left _ _)).trans bound
    obtain ⟨j,hj,H⟩ := large_terminates hr3 next still
    exact ⟨j,by omega,H⟩
termination_by r^(e+1) - q
decreasing_by omega

include w in
theorem block_forces_three {i r q : ℕ} (b : Block a i r q) : ∃ j ≥ i, Forces a j 3 := by
  by_cases big : 3 < r
  · let M := (Finset.range i).sup a
    have grow : M+1 < r^(M+1) := Nat.lt_pow_self b.hr.one_lt
    exact large_terminates w (e := M) big b (fun k hk h => by
      have hle : a k ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr hk)
      omega)
  · have h := b.hr.two_le
    have hr : r=2 ∨ r=3 := by omega
    rcases hr with rfl|rfl
    · exact ⟨i+3,by omega,(opening w (s := 3) b rfl).2.2⟩
    · exact ⟨i+3,by omega,(opening w (s := 2) b rfl).2.2⟩

include w in
theorem arbitrarily_late_block (N : ℕ) : ∃ i ≥ N, ∃ r q, Block a i r q := by
  classical
  let B := (Finset.range (N+3)).sup a
  obtain ⟨q,hbig,hq⟩ := Nat.exists_infinite_primes (B+4)
  obtain ⟨u,hu⟩ := all_primes_occur w.a0 w.a1 w.a2 w.rule w.pos w.inj q hq
  have occurs : ∃ i, q ∣ a i := ⟨u, hu ▸ dvd_refl q⟩
  let i := Nat.find occurs
  have hdiv : q ∣ a i := Nat.find_spec occurs
  have fresh : ∀ k < i, ¬q ∣ a k := fun _ hk => Nat.find_min occurs hk
  have late : N+3 ≤ i := by
    by_contra! hi
    have le : a i ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
    have := Nat.le_of_dvd (w.pos i) hdiv
    omega
  have hi3 : 3 ≤ i := by omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le' hi3
  rw [hn] at hdiv fresh
  obtain ⟨r,hr,⟨j,hj,hjd⟩,he,_⟩ := intro_product w.rule w.pos hq hdiv fresh
  have hrq : r < q := by
    rcases lt_trichotomy r q with h|rfl|h
    · exact h
    · exact (fresh j hj hjd).elim
    · obtain ⟨k,hk,hk'⟩ := smaller_seen w.a0 w.a1 w.a2 w.rule w.pos hr hq h hjd
      exact (fresh k (hk.trans hj) hk').elim
  exact ⟨n+3,by omega,r,q,by exact ⟨by omega,hr,hq,hrq,by omega,he,fresh⟩⟩

include w in
/-- Every positive multiple of 3 appears in any positive injective A361133 walk. -/
theorem all_multiples_of_three {m : ℕ} (hm : 0 < m) (hd : 3 ∣ m) : ∃ j, a j = m := by
  by_contra! absent
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 w.inj.nat_tendsto_atTop) (m+1))
  obtain ⟨i,hi,r,q,b⟩ := arbitrarily_late_block w N
  obtain ⟨j,hj,F⟩ := block_forces_three w b
  have upper := F.2 m hm (fun k _ => absent k) hd
  have lower := hN j (hi.trans hj)
  omega

theorem Walk.of_rule {a : ℕ → ℕ} (a0 : a 0 = 1) (a1 : a 1 = 2) (a2 : a 2 = 3)
    (rule : ∀ n, IsLeast {v : ℕ | 0 < v ∧ (∀ k < n+3, a k ≠ v) ∧
      AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))) : Walk a := by
  refine ⟨a0,a1,a2,rule,?_,?_⟩
  · intro n
    by_cases small : n < 3
    · interval_cases n <;> omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
    exact (rule j).1.1
  · have before (i j : ℕ) (h : i < j) : a i ≠ a j := by
      by_cases small : j < 3
      · interval_cases j <;> interval_cases i <;> omega
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ j by omega)
      exact (rule n).1.2.1 i h
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (before i j h he).elim
    · exact h
    · exact (before j i h he.symm).elim

/-- The p=3 instance of the odd-prime condition in the R1 reduction. -/
theorem powers_of_three_unbounded (a : ℕ → ℕ) (a0 : a 0 = 1) (a1 : a 1 = 2) (a2 : a 2 = 3)
    (rule : ∀ n, IsLeast {v : ℕ | 0 < v ∧ (∀ k < n+3, a k ≠ v) ∧
      AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3)))
    (bound : ℕ) : ∃ i e, bound < 3^e ∧ a i = 3^e := by
  obtain ⟨i,hi⟩ := all_multiples_of_three (Walk.of_rule a0 a1 a2 rule)
    (m := 3^(bound+1)) (pow_pos (by decide) _) (by simp [pow_succ])
  have grow : bound+1 < 3^(bound+1) := Nat.lt_pow_self (by decide)
  exact ⟨i,bound+1,by omega,hi⟩

#print axioms all_multiples_of_three
#print axioms powers_of_three_unbounded
end PrimeComb.Three
