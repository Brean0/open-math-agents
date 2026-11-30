import Solution

/-!
Finite barriers for prime order in the greedy digit-sum sequence OEIS A380494.
The original Lean statement credits Sudharsan Rajendiran. The imported
`DigitMultiple` lemmas work with the same sequence at index `x i = a (i+1)`.
-/

namespace DigitMultiple.Certificate

/-- Direct witness, or a finite set of mutually distinct inputs to another driver. -/
inductive Barrier (p d L : ℕ) : Prop where
  | direct {V : ℕ} (pos : 0 < V) (div : d ∣ V) (le : V ≤ L)
      (target : D V = p) : Barrier p d L
  | via {e V : ℕ} (B : Finset ℕ) (ep : 0 < e) (vp : 0 < V) (ev : e ∣ V)
      (target : D V = p) (members : ∀ y ∈ B, 0 < y ∧ d ∣ y ∧ y ≤ L ∧ D y = e)
      (many : V/e < B.card) : Barrier p d L

/-- Finite rows isolate a set of drivers until the first trigger of p. -/
structure Rows (p : ℕ) (A : Finset ℕ) : Prop where
  start : 2 ∈ A
  row : ∀ d ∈ A, ∃ L, Barrier p d L ∧
    ∀ y, 0 < y → d ∣ y → y < L → D y = p ∨ D y ∈ A

private noncomputable def idx (v : ℕ) := Function.invFun x v

private theorem x_idx {v : ℕ} (hv : 0 < v) : x (idx v) = v :=
  Function.invFun_eq (all_pos v hv)

private theorem earlier {i m : ℕ} (hm : 0 < m) (hd : D (x i) ∣ m) (hle : m ≤ x (i+1)) :
    idx m ≤ i+1 := by
  by_contra! hg
  have fresh : ∀ j ≤ i, x j ≠ m := by
    intro j hj eq
    have eq' := xinj (eq.trans (x_idx hm).symm)
    omega
  have hmin := greedyLe (k:=i) (m:=m) ⟨hm,fresh,hd⟩
  have eq : x (i+1) = m := by omega
  have := xinj (eq.trans (x_idx hm).symm)
  omega

theorem barrier_sound {p d L k : ℕ} (row : Barrier p d L) (drive : D (x k) = d)
    (nohit : ∀ j ≤ k+1, D (x j) ≠ p) : x (k+1) < L := by
  classical
  by_contra! crossed
  have occurred (v : ℕ) (vp : 0 < v) (vd : d ∣ v) (vl : v ≤ L) : idx v ≤ k+1 :=
    earlier vp (drive.symm ▸ vd) (by omega)
  cases row with
  | direct vp dv vl tar =>
    exact nohit _ (occurred _ vp dv vl) (by rw [x_idx vp,tar])
  | @via e V B ep vp ev tar mem many =>
    have absent (j : ℕ) (hj : j ≤ k+1) : x j ≠ V := by
      intro eq
      exact nohit j hj (eq ▸ tar)
    let f (y : ℕ) := if idx y = k+1 then 0 else x (idx y+1) / e
    have facts (y : ℕ) (hy : y ∈ B) (hn : idx y ≠ k+1) :
        e ∣ x (idx y+1) ∧ 0 < x (idx y+1)/e ∧ x (idx y+1)/e < V/e := by
      obtain ⟨pos,div,le,drv⟩ := mem y hy
      have hi : idx y ≤ k := by have := occurred _ pos div le; omega
      have hdrive : D (x (idx y)) = e := by rw [x_idx pos,drv]
      have div' := (step (idx y)).2.2
      rw [hdrive] at div'
      have le' := greedyLe (k:=idx y) (m:=V) ⟨vp, fun j hj => absent j (by omega), hdrive.symm ▸ ev⟩
      have lt' : x (idx y+1) < V := lt_of_le_of_ne le' (absent _ (by omega))
      exact ⟨div',Nat.div_pos (Nat.le_of_dvd (xpos _) div') ep,
        (Nat.div_lt_iff_lt_mul ep).2 (by rwa [Nat.div_mul_cancel ev])⟩
    have maps (y : ℕ) (hy : y ∈ B) : f y ∈ Finset.range (V/e) := by
      apply Finset.mem_range.mpr
      by_cases hn : idx y = k+1
      · simpa [f,hn] using Nat.div_pos (Nat.le_of_dvd vp ev) ep
      · simpa [f,hn] using (facts y hy hn).2.2
    have inj : Set.InjOn f B := by
      intro y hy z hz eq
      have yi := x_idx (mem y hy).1
      have zi := x_idx (mem z hz).1
      by_cases ys : idx y = k+1 <;> by_cases zs : idx z = k+1
      · exact yi.symm.trans ((congrArg x (ys.trans zs.symm)).trans zi)
      · simp only [f,if_pos ys,if_neg zs] at eq
        have := (facts z hz zs).2.1
        omega
      · simp only [f,if_neg ys,if_pos zs] at eq
        have := (facts y hy ys).2.1
        omega
      · simp only [f,if_neg ys,if_neg zs] at eq
        have eq' := congrArg (· * e) eq
        rw [Nat.div_mul_cancel (facts y hy ys).1,Nat.div_mul_cancel (facts z hz zs).1] at eq'
        have ii := xinj eq'
        have ij : idx y = idx z := by omega
        exact yi.symm.trans ((congrArg x ij).trans zi)
    have bound := Finset.card_le_card_of_injOn f maps inj
    simp only [Finset.card_range] at bound
    omega

theorem driver_closure {p : ℕ} {A : Finset ℕ} (cert : Rows p A) (n : ℕ)
    (nohit : ∀ j ≤ n, D (x j) ≠ p) : D (x n) ∈ A := by
  induction n with
  | zero => simpa only [x0,show D 1 = 2 by decide] using cert.start
  | succ k ih =>
    have hk := ih (fun j hj => nohit j (by omega))
    obtain ⟨L,barr,closed⟩ := cert.row _ hk
    obtain target|good := closed (x (k+1)) (xpos _) (step k).2.2 (barrier_sound barr rfl nohit)
    · exact (nohit _ le_rfl target).elim
    · exact good

private theorem driver_gt_one (k : ℕ) : 1 < D (x k) := by
  have hx := (xpos k).ne'
  have hlast := Nat.getLast_digit_ne_zero 10 hx
  have le := List.le_sum_of_mem (xs := (Nat.digits 10 (x k)))
    (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hx))
  change 1 < (Nat.digits 10 (x k)).sum + 1
  omega

/-- Any prime appearing before p in the canonical indexed sequence (offset one)
belongs to the certified finite set of drivers. -/
theorem prime_predecessor_mem {p q i j : ℕ} {A : Finset ℕ} (cert : Rows p A)
    (hq : q.Prime) (hitq : x i = q) (hitp : x j = p) (lt : i < j) : q ∈ A := by
  have qi : i ≠ 0 := by
    intro eq
    exact hq.ne_one (hitq.symm.trans (eq ▸ x0))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero qi
  have dq : D (x k) = q := (hq.eq_one_or_self_of_dvd _ (hitq ▸ (step k).2.2)).resolve_left
    (Nat.ne_of_gt (driver_gt_one k))
  rw [← dq]
  apply driver_closure cert
  intro h lo eq
  have pp : 0<p := hitp ▸ xpos j
  have div : D (x h) ∣ p := eq ▸ dvd_refl _
  have hh := (step h).2.2
  rw [eq] at hh
  have hi := earlier pp div (Nat.le_of_dvd (xpos _) hh)
  have hj : idx p = j := xinj ((x_idx pp).trans hitp.symm)
  omega

/-- If the certified set contains no larger prime, p precedes every larger prime. -/
theorem before_all_larger {p : ℕ} {A : Finset ℕ} (cert : Rows p A)
    (only : ∀ q ∈ A, q.Prime → q ≤ p) {i j : ℕ}
    (hitp : x i = p) (prime : (x j).Prime) (large : p < x j) : i < j := by
  by_contra! h
  rcases h.eq_or_lt with eq|lt
  · subst j; omega
  · exact (Nat.not_le.mpr large) (only _ (prime_predecessor_mem cert prime rfl hitp lt) prime)

#print axioms prime_predecessor_mem
#print axioms before_all_larger
end DigitMultiple.Certificate
