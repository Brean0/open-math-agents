import OMAStatements.S_oeis_a358026

namespace PrimeThreeCase
open OMA.S_oeis_a358026

noncomputable abbrev x (i : ℕ) := a (i+1)

theorem terms_length (k : ℕ) : (terms k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem stable {k n m : ℕ} (hkn : k ≤ n) (hm : m < k+3) :
    (terms n).reverse.getD m 0 = (terms k).reverse.getD m 0 := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [terms, List.reverse_cons, List.getD_append, ih]
    simp [terms_length]; omega

theorem x0 : x 0 = 1 := by rw [x,a,stable (k:=0) (by decide) (by decide)]; rfl
theorem x1 : x 1 = 2 := by rw [x,a,stable (k:=0) (by decide) (by decide)]; rfl
theorem x2 : x 2 = 3 := by rw [x,a,stable (k:=0) (by decide) (by decide)]; rfl

theorem termStep (k : ℕ) : x (k+3) = next (terms k) := by
  rw [x,a,stable (k := k+1) (by omega) (by omega)]
  rw [terms, List.reverse_cons, List.getD_append_right]
  · simp [terms_length,List.getD]
  · simp [terms_length]

theorem memTerms (k m : ℕ) : m ∈ terms k ↔ ∃ i < k+3, x i = m := by
  induction k with
  | zero =>
    change m ∈ [3,2,1] ↔ ∃ i < 3, x i = m
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨2,by decide,x2⟩
      · exact ⟨1,by decide,x1⟩
      · exact ⟨0,by decide,x0⟩
    · rintro ⟨i,hi,rfl⟩; interval_cases i <;> simp [x0,x1,x2]
  | succ k ih =>
    rw [terms,List.mem_cons,← termStep,ih]
    constructor
    · rintro (rfl|⟨i,hi,he⟩)
      · exact ⟨k+3,by omega,rfl⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      rcases lt_or_ge i (k+3) with h|h
      · exact Or.inr ⟨i,h,he⟩
      · exact Or.inl (by simpa [show i=k+3 by omega] using he.symm)

theorem heads (k : ℕ) : (terms k).getD 0 0 = x (k+2) ∧ (terms k).getD 1 0 = x (k+1) := by
  induction k with
  | zero => exact ⟨x2.symm,x1.symm⟩
  | succ k ih => exact ⟨(termStep k).symm,ih.1⟩

def Unused (i v : ℕ) := ∀ k < i, x k ≠ v

def Eligible (k v : ℕ) := 0 < v ∧ Unused (k+3) v ∧ Rule (x (k+1)) (x (k+2)) v

theorem stepEq (k : ℕ) : x (k+3) = sInf {v | Eligible k v} := by
  rw [termStep,next,(heads k).1,(heads k).2]
  congr 1
  ext m
  simp [Eligible,Unused,memTerms]

theorem greedyLe {k m : ℕ} (h : Eligible k m) : x (k+3) ≤ m := by
  rw [stepEq]; exact Nat.sInf_le h

noncomputable def M (i : ℕ) := (Finset.range i).sup x

theorem leM {i k : ℕ} (h : k < i) : x k ≤ M i := Finset.le_sup (f := x) (Finset.mem_range.mpr h)

theorem unusedLarge {i v : ℕ} (h : M i < v) : Unused i v := fun _ hk he => h.not_ge (he ▸ leM hk)

theorem gtGcd {p u v : ℕ} (hp : p.Prime) (hu : p ∣ u) (hv : p ∣ v) (vpos : 0 < v) :
    1 < u.gcd v := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ vpos) (Nat.dvd_gcd hu hv))

private theorem existsEligible {k : ℕ} (hi : 1 < x (k+1)) (hj : 1 < x (k+2)) : ∃ v, Eligible k v := by
  obtain ⟨q,hq,hP⟩ := Nat.exists_infinite_primes (M (k+3)+1)
  have hiq : x (k+1) < q := lt_of_le_of_lt (leM (i:=k+3) (by omega)) (by omega)
  have hjq : x (k+2) < q := lt_of_le_of_lt (leM (i:=k+3) (by omega)) (by omega)
  by_cases cop : Nat.gcd (x (k+1)) (x (k+2)) = 1
  · let v := x (k+1)*x (k+2)*q
    have H1 : x (k+1) ∣ v := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have H2 : x (k+2) ∣ v := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have qle : q ≤ v := Nat.le_mul_of_pos_left q (Nat.mul_pos (by omega) (by omega))
    refine ⟨v,by omega,unusedLarge (by omega),Or.inl ⟨cop,?_,?_⟩⟩
    · rwa [Nat.gcd_eq_right H1]
    · rwa [Nat.gcd_eq_right H2]
  have gcdpos := Nat.gcd_pos_of_pos_left (x (k+2)) (show 0 < x (k+1) by omega)
  by_cases sub : ∀ p : ℕ, p.Prime → p ∣ x (k+2) → p ∣ x (k+1)
  · exact ⟨q,hP.pos,unusedLarge (by omega),Or.inr (Or.inl ⟨by omega,sub,
      hP.coprime_iff_not_dvd.mpr (fun h => hiq.not_ge (Nat.le_of_dvd (by omega) h)),
      hP.coprime_iff_not_dvd.mpr (fun h => hjq.not_ge (Nat.le_of_dvd (by omega) h))⟩)⟩
  push Not at sub
  obtain ⟨p,hp,hd,hn⟩ := sub
  have qle := Nat.le_mul_of_pos_left q hp.pos
  exact ⟨p*q,Nat.mul_pos hp.pos hP.pos,unusedLarge (by omega),Or.inr (Or.inr
    ⟨by omega,⟨p,hp,hd,hn⟩,p,hp,hd,hn,dvd_mul_right _ _⟩)⟩

private theorem lastPair (k : ℕ) : 1 < x (k+1) ∧ 1 < x (k+2) := by
  induction k with
  | zero => exact ⟨by rw [x1]; decide,by rw [x2]; decide⟩
  | succ k ih =>
    have h : Eligible k (x (k+3)) := by rw [stepEq]; exact Nat.sInf_mem (existsEligible ih.1 ih.2)
    have hne := h.2.1 0 (by omega)
    have hp := h.1
    exact ⟨ih.2,by change 1 < x (k+3); rw [x0] at hne; omega⟩

theorem step (k : ℕ) : Eligible k (x (k+3)) := by
  rw [stepEq]; exact Nat.sInf_mem (existsEligible (lastPair k).1 (lastPair k).2)

theorem xpos (k : ℕ) : 0 < x k := by
  cases k with
  | zero => rw [x0]; decide
  | succ k => exact Nat.zero_lt_of_lt (lastPair k).1

theorem xinj : Function.Injective x := by
  have before (i j : ℕ) (h : i < j) : x i ≠ x j := by
    by_cases small : j < 3
    · interval_cases j <;> interval_cases i <;> simp [x0,x1,x2]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ j by omega)
    exact (step n).2.1 i h
  exact fun i j he => le_antisymm (le_of_not_gt (fun h => before j i h he.symm))
    (le_of_not_gt (fun h => before i j h he))

end PrimeThreeCase

namespace PrimeThreeCase
open OMA.S_oeis_a358026

def Bcase (k : ℕ) := 1 < (x (k+1)).gcd (x (k+2)) ∧
  ∀ p, p.Prime → p ∣ x (k+2) → p ∣ x (k+1)

def Cprime (k p : ℕ) := p.Prime ∧ p ∣ x (k+2) ∧ ¬p ∣ x (k+1)

def Ccase (k : ℕ) := 1 < (x (k+1)).gcd (x (k+2)) ∧ ∃ p, Cprime k p

theorem Bcop {k : ℕ} (b : Bcase k) : (x (k+3)).Coprime (x (k+1)) ∧ (x (k+3)).Coprime (x (k+2)) := by
  rcases (step k).2.2 with ⟨h,_⟩|⟨_,_,hs⟩|⟨_,⟨p,hp,hd,hn⟩,_⟩
  · have := b.1; omega
  · exact hs
  · exact (hn (b.2 p hp hd)).elim

theorem Beligible {k v : ℕ} (b : Bcase k) (hv : 0 < v) (u : Unused (k+3) v)
    (hi : v.Coprime (x (k+1))) (hj : v.Coprime (x (k+2))) : x (k+3) ≤ v :=
  greedyLe ⟨hv,u,Or.inr (Or.inl ⟨b.1,b.2,hi,hj⟩)⟩

theorem Cdiv {k : ℕ} (c : Ccase k) : ∃ p, Cprime k p ∧ p ∣ x (k+3) := by
  rcases (step k).2.2 with ⟨h,_⟩|⟨_,h,_⟩|⟨_,_,p,hp,hd,hn,hm⟩
  · have := c.1; omega
  · obtain ⟨p,hp,hd,hn⟩ := c.2; exact (hn (h p hp hd)).elim
  · exact ⟨p,⟨hp,hd,hn⟩,hm⟩

theorem Celigible {k p v : ℕ} (h : 1 < (x (k+1)).gcd (x (k+2))) (c : Cprime k p)
    (hv : 0 < v) (u : Unused (k+3) v) (hd : p ∣ v) : x (k+3) ≤ v :=
  greedyLe ⟨hv,u,Or.inr (Or.inr ⟨h,⟨p,c⟩,p,c.1,c.2.1,c.2.2,hd⟩)⟩

theorem nonBcommon {k : ℕ} (b : ¬Bcase k) : 1 < (x (k+2)).gcd (x (k+3)) := by
  rcases (step k).2.2 with ⟨_,_,h⟩|⟨h,hs,_⟩|⟨_,_,p,hp,hd,_,hm⟩
  · rwa [Nat.gcd_comm]
  · exact (b ⟨h,hs⟩).elim
  · exact gtGcd hp hd hm (xpos _)

theorem C_after_nonB {k : ℕ} (h : ¬Bcase k) (h' : ¬Bcase (k+1)) : Ccase (k+1) := by
  have common := nonBcommon h
  refine ⟨common,?_⟩
  by_contra! no
  apply h'
  refine ⟨common,fun p hp hd => ?_⟩
  by_contra hn
  exact no p ⟨hp,hd,hn⟩

private theorem fresh_on_C_tail {K : ℕ} (tailC : ∀ k ≥ K, Ccase k) :
    ∃ n ≥ K, ∃ q, q.Prime ∧ q ∣ x (n+3) ∧ ∀ j < n+3, ¬q ∣ x j := by
  classical
  let B := M (K+3)
  have reaches : ∃ q i, q.Prime ∧ B < q ∧ q ∣ x i := by
    by_contra! small
    obtain ⟨Q,hQ,hQP⟩ := Nat.exists_infinite_primes (B+1)
    have never (i) : ¬Q ∣ x i := small Q i hQP (by omega)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 xinj.nat_tendsto_atTop) (B*Q+1))
    let k := max N K
    obtain ⟨p,hp,_⟩ := Cdiv (tailC k (le_max_right _ _))
    have ple : p ≤ B := by by_contra! h; exact small p (k+2) hp.1 h hp.2.1
    have up := Celigible (tailC k (le_max_right _ _)).1 hp (Nat.mul_pos hp.1.pos hQP.pos)
      (fun j _ he => never j (he ▸ dvd_mul_left Q p)) (dvd_mul_right p Q)
    have low := hN (k+3) (le_trans (le_max_left N K) (by omega))
    have := Nat.mul_le_mul_right Q ple
    omega
  obtain ⟨q,j,hq,hlarge,hj⟩ := reaches
  let E : ∃ i, q ∣ x i := ⟨j,hj⟩
  let i := Nat.find E
  have hi : q ∣ x i := Nat.find_spec E
  have late : K+3 ≤ i := by
    by_contra! h
    have le : x i ≤ B := leM h
    have := Nat.le_of_dvd (xpos _) hi
    omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
  refine ⟨n,by omega,q,hq,hn ▸ hi,?_⟩
  intro j hj
  exact Nat.find_min E (by change j < i; omega)

theorem arbitrarily_B (N : ℕ) : ∃ k ≥ N, Bcase k := by
  by_contra! noB
  have tailC (k) (hk : k ≥ N+1) : Ccase k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    exact C_after_nonB (noB j (by omega)) (noB (j+1) (by omega))
  obtain ⟨n,hn,q,hq,hd,fresh⟩ := fresh_on_C_tail tailC
  obtain ⟨r,hr,hrd⟩ := Cdiv (tailC n hn)
  have rne : r ≠ q := fun h => fresh (n+2) (by omega) (h ▸ hr.2.1)
  have product := ((Nat.coprime_primes hr.1 hq).2 rne).mul_dvd_of_dvd_of_dvd hrd hd
  have bound := Celigible (tailC n hn).1 hr (Nat.mul_pos hr.1.pos hq.pos)
    (fun j hj he => fresh j hj (he ▸ dvd_mul_left q r)) (dvd_mul_right r q)
  have eq := le_antisymm bound (Nat.le_of_dvd (xpos _) product)
  obtain ⟨s,hs,hsd⟩ := Cdiv (tailC (n+1) (by omega))
  have sf : s ∣ r*q := eq ▸ hs.2.1
  have sq : s=q := by
    rcases hs.1.dvd_mul.mp sf with h|h
    · exact (hs.2.2 (((Nat.prime_dvd_prime_iff_eq hs.1 hr.1).mp h).symm ▸ hr.2.1)).elim
    · exact (Nat.prime_dvd_prime_iff_eq hs.1 hq).mp h
  have qprime : Cprime (n+1) q := sq ▸ hs
  have qUnused : Unused (n+4) q := by
    intro j hj he
    rcases lt_or_ge j (n+3) with h|h
    · exact fresh j h (he ▸ dvd_refl _)
    · rw [show j=n+3 by omega,eq] at he
      have := Nat.mul_lt_mul_of_pos_right hr.1.one_lt hq.pos
      simp at this
      omega
  have qle := Celigible (tailC (n+1) (by omega)).1 qprime hq.pos qUnused (dvd_refl _)
  have single : x (n+4) = q := le_antisymm qle (Nat.le_of_dvd (xpos _) (sq ▸ hsd))
  obtain ⟨t,ht,hdt,hnt⟩ := (tailC (n+2) (by omega)).2
  have tdiv : t ∣ q := single ▸ hdt
  exact hnt (show t ∣ x (n+3) from ((Nat.prime_dvd_prime_iff_eq ht hq).mp tdiv).symm ▸ hd)

private theorem notBoth {p u v : ℕ} (hp : p.Prime) (cop : u.Coprime v)
    (hu : p ∣ u) : ¬p ∣ v := fun hv => hp.not_dvd_one (cop ▸ Nat.dvd_gcd hu hv)

/-- Every prime power occurs in the canonical sequence. -/
theorem all_prime_powers {p : ℕ} (hp : p.Prime) (e : ℕ) : ∃ i, x i = p^e := by
  by_cases he : e = 0
  · exact ⟨0,by simp [he,x0]⟩
  have pd : p ∣ p^e := by obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he; simp [pow_succ]
  have pp : 0 < p^e := pow_pos hp.pos _
  by_contra! missing
  have unused (k) : Unused k (p^e) := fun j _ => missing j
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 xinj.nat_tendsto_atTop) (p^e+1))
  have no_entry (k : ℕ) (hk : N ≤ k) (old : ¬p ∣ x (k+2)) : ¬p ∣ x (k+3) := by
    intro enters
    by_cases b : Bcase k
    · obtain ⟨bi,bj⟩ := Bcop b
      have pi := notBoth hp bi enters
      have pj := notBoth hp bj enters
      have up := Beligible b pp (unused _) ((hp.coprime_iff_not_dvd.mpr pi).pow_left _)
        ((hp.coprime_iff_not_dvd.mpr pj).pow_left _)
      have := hN (k+3) (by omega)
      omega
    · have c : Cprime (k+1) p := ⟨hp,enters,old⟩
      have up := Celigible (k:=k+1) (nonBcommon b) c pp (unused _) pd
      have := hN (k+4) (by omega)
      change x (k+4) ≤ p^e at up
      omega
  obtain ⟨k,hk,b⟩ := arbitrarily_B N
  have free : ¬p ∣ x (k+3) := by
    intro h
    exact no_entry k hk (notBoth hp (Bcop b).2 h) h
  have tail (j : ℕ) (hj : k+3 ≤ j) : ¬p ∣ x j := by
    induction j, hj using Nat.le_induction with
    | base => exact free
    | succ j hj ih =>
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
      rw [ht] at ih ⊢
      exact no_entry t (by omega) ih
  obtain ⟨t,ht,bt⟩ := arbitrarily_B (k+3)
  have ti := tail (t+1) (by omega)
  have tj := tail (t+2) (by omega)
  have up := Beligible bt pp (unused _) ((hp.coprime_iff_not_dvd.mpr ti).pow_left _)
    ((hp.coprime_iff_not_dvd.mpr tj).pow_left _)
  have := hN (t+3) (by omega)
  omega

#print axioms all_prime_powers
#print axioms arbitrarily_B
end PrimeThreeCase

namespace PrimeThreeCase.Cover
open OMA.S_oeis_a358026

private noncomputable abbrev y (k : ℕ) := x (k+2)
private def reset (k : ℕ) := (y k).Coprime (y (k+1))
private def meets (m v : ℕ) := ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ v
private def covers (m v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → p ∣ v

private theorem lateAbove (m : ℕ) : ∃ N, ∀ n ≥ N, m < x n := by
  induction m with
  | zero => exact ⟨0, fun n _ => xpos n⟩
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases occurs : ∃ i, x i = m+1
    · obtain ⟨i,hi⟩ := occurs
      refine ⟨max N (i+1),fun n hn => ?_⟩
      have hlo := hN n (le_trans (le_max_left _ _) hn)
      have hlt : i < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
      have hne : x n ≠ m+1 := fun h => hlt.ne' (xinj (h.trans hi.symm))
      omega
    · refine ⟨N,fun n hn => ?_⟩
      have hlo := hN n hn
      have hne : x n ≠ m+1 := fun h => occurs ⟨n,h⟩
      omega

private theorem resetFields {k : ℕ} (h : reset k) :
    1 < (x (k+1)).gcd (x (k+2)) ∧
    (∀ p : ℕ, p.Prime → p ∣ x (k+2) → p ∣ x (k+1)) ∧
    (x (k+3)).Coprime (x (k+1)) ∧ (x (k+3)).Coprime (x (k+2)) := by
  change (x (k+2)).Coprime (x (k+3)) at h
  rcases (step k).2.2 with ⟨_,_,hA⟩ | hB | ⟨_,_,p,hp,hj,_,hv⟩
  · exact False.elim ((Nat.not_lt_of_ge (le_of_eq h.symm)) hA)
  · exact hB
  · have hg := gtGcd hp hj hv (xpos _)
    exact False.elim ((Nat.not_lt_of_ge (le_of_eq h)) hg)

private theorem resetOfPred {k : ℕ} (hg : 1 < (x (k+1)).gcd (x (k+2)))
    (hs : ∀ p : ℕ, p.Prime → p ∣ x (k+2) → p ∣ x (k+1)) : reset k := by
  rcases (step k).2.2 with ⟨hA,_⟩ | hB | ⟨_,⟨p,hp,hj,hn⟩,_⟩
  · omega
  · exact (show (x (k+3)).Coprime (x (k+2)) from hB.2.2.2).symm
  · exact (hn (hs p hp hj)).elim

private theorem separated {k : ℕ} (h : reset k) : ¬ reset (k+1) := by
  intro hh
  have t := (resetFields hh).1
  change (x (k+2)).gcd (x (k+3)) = 1 at h
  change 1 < (x (k+2)).gcd (x (k+3)) at t
  omega

private theorem fieldSubset {m K : ℕ} (hm : 0 < m) (missing : ∀ i, x i ≠ m)
    (large : ∀ n ≥ K, m < x n) {k p : ℕ} (hk : K ≤ k)
    (hn : ¬ reset k) (hp : p.Prime) (hpm : p ∣ m) (hj : p ∣ y (k+1)) : p ∣ y k := by
  by_contra hi
  have gp : 0 < (y k).gcd (y (k+1)) := Nat.gcd_pos_of_pos_left (y (k+1)) (xpos (k+2))
  have hg : 1 < (y k).gcd (y (k+1)) := by
    change ¬ (y k).gcd (y (k+1)) = 1 at hn
    omega
  have elig : Eligible (k+1) m :=
    ⟨hm,fun i _ => missing i,Or.inr (Or.inr ⟨hg,⟨p,hp,hj,hi⟩,p,hp,hj,hi,hpm⟩)⟩
  exact (large _ (by omega)).not_ge (greedyLe elig)

private theorem leftMeets {m K k : ℕ} (hm : 0 < m) (missing : ∀ i, x i ≠ m)
    (large : ∀ n ≥ K, m < x n) (hk : K ≤ k) (hr : reset k) : meets m (x (k+1)) := by
  by_contra no
  obtain ⟨hg,hs,_,_⟩ := resetFields hr
  have cop1 : m.Coprime (x (k+1)) := by
    by_contra hc
    exact no (Nat.Prime.not_coprime_iff_dvd.mp hc)
  have cop2 : m.Coprime (x (k+2)) := by
    by_contra hc
    obtain ⟨p,hp,hm',hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact no ⟨p,hp,hm',hs p hp hj⟩
  have elig : Eligible k m := ⟨hm,fun i _ => missing i,Or.inr (Or.inl ⟨hg,hs,cop1,cop2⟩)⟩
  exact (large _ (by omega)).not_ge (greedyLe elig)

private theorem resetMisses {m K k : ℕ} (hm : 0 < m) (missing : ∀ i, x i ≠ m)
    (large : ∀ n ≥ K, m < x n) (hk : K ≤ k) (hr : reset k) : ¬ covers m (y (k+1)) := by
  intro hall
  obtain ⟨p,hp,hpm,hi⟩ := leftMeets hm missing large hk hr
  have cop := (resetFields hr).2.2.1
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hall p hp hpm,hi⟩) cop

private theorem resetMeets {m K k : ℕ} (hm : 0 < m) (missing : ∀ i, x i ≠ m)
    (large : ∀ n ≥ K, m < x n) (unbounded : ∀ N, ∃ k ≥ N, reset k)
    (hk : K ≤ k) (hr : reset k) : meets m (y (k+1)) := by
  by_contra no
  have tail (n : ℕ) (hn : k+1 ≤ n) : ¬ meets m (y n) ∧ ¬ reset n := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨no,separated hr⟩
    | succ n hn ih =>
      constructor
      · rintro ⟨p,hp,hpm,hj⟩
        exact ih.1 ⟨p,hp,hpm,fieldSubset hm missing large (by omega) ih.2 hp hpm hj⟩
      · intro h
        exact ih.1 (leftMeets hm missing large (by omega) h)
  obtain ⟨n,hn,h⟩ := unbounded (k+1)
  exact (tail n hn).2 h

private theorem eventuallyNoCover {m K : ℕ} (hm : 0 < m) (missing : ∀ i, x i ≠ m)
    (large : ∀ n ≥ K, m < x n) (unbounded : ∀ N, ∃ k ≥ N, reset k) :
    ∃ L ≥ K, ∀ i ≥ L, ¬ covers m (x i) := by
  obtain ⟨k,hk,hr⟩ := unbounded K
  have tail (n : ℕ) (hn : k+1 ≤ n) : ¬ covers m (y n) := by
    induction n, hn using Nat.le_induction with
    | base => exact resetMisses hm missing large hk hr
    | succ n hn ih =>
      by_cases h : reset n
      · exact resetMisses hm missing large (by omega) h
      · intro hall
        exact ih (fun p hp hpm => fieldSubset hm missing large (by omega) h hp hpm (hall p hp hpm))
  refine ⟨k+3,by omega,fun i hi => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
  exact tail n (by omega)

private theorem onlyPrime {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q^e) : p = q :=
  (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

private theorem cannotBeA {i j q e : ℕ} (hq : q.Prime) (hc : i.Coprime j)
    (gi : 1 < (q^e).gcd i) (gj : 1 < (q^e).gcd j) : False := by
  obtain ⟨p,hp,hpQ,hpi⟩ := Nat.Prime.not_coprime_iff_dvd.mp
    (show ¬ (q^e).Coprime i from fun h => gi.ne' h)
  obtain ⟨r,hr,hrQ,hrj⟩ := Nat.Prime.not_coprime_iff_dvd.mp
    (show ¬ (q^e).Coprime j from fun h => gj.ne' h)
  obtain rfl := onlyPrime hp hq hpQ
  obtain rfl := onlyPrime hr hp hrQ
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,hpi,hrj⟩) hc

theorem all_positive_of_cases
    (unboundedB : ∀ N, ∃ k ≥ N, 1 < (x (k+1)).gcd (x (k+2)) ∧
        ∀ p : ℕ, p.Prime → p ∣ x (k+2) → p ∣ x (k+1))
    (powers : ∀ p : ℕ, p.Prime → ∀ e : ℕ, ∃ i, x i = p^e)
    (m : ℕ) (hm : 0 < m) : ∃ i, x i = m := by
  by_contra! missing
  have resets (N : ℕ) : ∃ k ≥ N, reset k := by
    obtain ⟨k,hk,hg,hs⟩ := unboundedB N
    exact ⟨k,hk,resetOfPred hg hs⟩
  obtain ⟨K,large⟩ := lateAbove m
  obtain ⟨L,hLK,hL⟩ := eventuallyNoCover hm missing large resets
  obtain ⟨q,hq,hP⟩ := Nat.exists_infinite_primes (m+1)
  let u := q*m*(M L+1)
  have qmpos : 0 < q*m := Nat.mul_pos hP.pos hm
  have hu : M L < u := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ qmpos)
  have hmu : m ∣ u := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hqu : q ∣ u := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have uMissing (i : ℕ) : x i ≠ u := by
    intro he
    by_cases hi : i < L
    · exact hu.not_ge (he ▸ leM hi)
    · apply hL i (by omega)
      exact fun p _ hpm => he ▸ dvd_trans hpm hmu
  let e := max u (M (K+3))
  have hpower : e < q^e := Nat.lt_pow_self hP.one_lt
  obtain ⟨i,hi⟩ := powers q hP e
  have ile : K+3 ≤ i := by
    by_contra! hn
    have hh := leM hn
    have he : M (K+3) ≤ e := le_max_right _ _
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
  have hk : K ≤ k := by omega
  have aboveU : u < x (k+3) := hi ▸ lt_of_le_of_lt (le_max_left _ _) hpower
  rcases (step k).2.2 with ⟨hc,gi,gj⟩ | hB | ⟨hg,hex,p,hp,hj,hn,hv⟩
  · exact cannotBeA hP hc (hi ▸ gi) (hi ▸ gj)
  · have hr : reset k := resetOfPred hB.1 hB.2.1
    obtain ⟨p,hp,hpm,hpv⟩ := resetMeets hm missing large resets hk hr
    change p ∣ x (k+3) at hpv
    have hpq := onlyPrime hp hP (hi ▸ hpv)
    have hle := Nat.le_of_dvd hm hpm
    omega
  · have hpq := onlyPrime hp hP (hi ▸ hv)
    have poss : Eligible k u := ⟨by omega,fun i _ => uMissing i,
      Or.inr (Or.inr ⟨hg,hex,p,hp,hj,hn,hpq ▸ hqu⟩)⟩
    exact aboveU.not_ge (greedyLe poss)

theorem positive_permutation : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro n hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact xpos i
  · rintro n hn j hj he
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hj
    have hik : i = k := xinj he
    exact congrArg (· + 1) hik
  · rintro m hm
    obtain ⟨i,hi⟩ := all_positive_of_cases arbitrarily_B (fun _ hp e => all_prime_powers hp e) m hm
    exact ⟨i+1,by simp,hi⟩

#print axioms positive_permutation

end PrimeThreeCase.Cover
