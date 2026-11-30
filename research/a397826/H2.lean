import OMAReductions.R_oeis_a397826_R1

-- Credit: @Brean0

/-!
# Prefix closure of the greedy hexagonal sequence

An unused integer whose prime divisors all divide the chosen term is
eligible at the same cell. The least-choice rule therefore forces any
such integer below the chosen term to have occurred already.
-/

namespace GreedyHex
open OMA.S_oeis_a397826

theorem tab_length (i : ℕ) : (tab i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [tab,ih]

private noncomputable def choice (i : ℕ) :=
  if i = 0 then 2 else sInf {m : ℕ | 2 < m ∧ m ∉ tab i ∧
    ∀ j < i, Adj (pos j) (pos i) → Nat.Coprime m ((tab i).getD j 0)}

private theorem b_step (i : ℕ) : b i = choice i := by
  change (tab i ++ [choice i]).getD i 0 = choice i
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (tab_length i).le]
  simp [tab_length]

theorem b_zero : b 0 = 2 := rfl

theorem tab_append (i : ℕ) : tab (i+1) = tab i ++ [b i] := by
  rw [b_step]
  rfl

theorem tab_get {j i : ℕ} (hj : j < i) : (tab i).getD j 0 = b j := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : j=i
    · subst j; rfl
    · have hji : j < i := by omega
      rw [tab_append,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa [tab_length] using hji)]
      exact ih hji

theorem tab_mem {m i : ℕ} : m ∈ tab i ↔ ∃ j < i, b j=m := by
  induction i with
  | zero => simp [tab]
  | succ i ih =>
    rw [tab_append,List.mem_append,ih]
    simp only [List.mem_singleton]
    constructor
    · rintro (⟨j,hj,he⟩|he)
      · exact ⟨j,by omega,he⟩
      · exact ⟨i,by omega,he.symm⟩
    · rintro ⟨j,hj,he⟩
      by_cases h : j=i
      · exact Or.inr (h ▸ he.symm)
      · exact Or.inl ⟨j,by omega,he⟩

def Eligible (i m : ℕ) : Prop := 2 < m ∧ (∀ j < i, b j ≠ m) ∧
  ∀ j < i, Adj (pos j) (pos i) → Nat.Coprime m (b j)

theorem rule {i : ℕ} (hi : i ≠ 0) : b i = sInf {m : ℕ | Eligible i m} := by
  rw [b_step, choice,if_neg hi]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, Eligible,tab_mem,not_exists,not_and]
  constructor
  · rintro ⟨hm,hu,hc⟩
    exact ⟨hm,hu,fun j hj ha => by simpa only [tab_get hj] using hc j hj ha⟩
  · rintro ⟨hm,hu,hc⟩
    exact ⟨hm,hu,fun j hj ha => by simpa only [tab_get hj] using hc j hj ha⟩

theorem greedy_le (i m : ℕ) (hi : i ≠ 0) (hm : 2 < m) (unused : ∀ j < i, b j ≠ m)
    (ok : ∀ j < i, Adj (pos j) (pos i) → Nat.Coprime m (b j)) : b i ≤ m := by
  rw [rule hi]
  exact Nat.sInf_le (show Eligible i m from ⟨hm,unused,ok⟩)

private theorem eligibleExists {i : ℕ} (hpos : ∀ j < i, 0 < b j) :
    ∃ m, Eligible i m := by
  let M := ∑ j ∈ Finset.range i, b j
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (M+3)
  have hsmall (j : ℕ) (hj : j < i) : b j < q := by
    have hle : b j ≤ M :=
      Finset.single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    omega
  exact ⟨q,by omega,fun j hj => (hsmall j hj).ne,
    fun j hj _ => Nat.coprime_of_lt_prime (hpos j hj).ne' (hsmall j hj) hp⟩

theorem b_ge_two (i : ℕ) : 2 ≤ b i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i=0
    · subst i; rw [b_zero]
    · have he := eligibleExists (i:=i) (fun j hj => lt_of_lt_of_le (by decide) (ih j hj))
      have h : Eligible i (b i) := by rw [rule hi]; exact Nat.sInf_mem he
      exact h.1.le

theorem b_eligible {i : ℕ} (hi : i≠0) : Eligible i (b i) := by
  rw [rule hi]
  exact Nat.sInf_mem (eligibleExists fun j _ => lt_of_lt_of_le (by decide) (b_ge_two j))

theorem b_injective : Function.Injective b := by
  intro i j he
  rcases lt_trichotomy i j with hij|hij|hji
  · exact ((b_eligible (i:=j) (by omega)).2.1 i hij he).elim
  · exact hij
  · exact ((b_eligible (i:=i) (by omega)).2.1 j hji he.symm).elim

theorem prefixClosure (i m : ℕ) (hm : 2 ≤ m) (hi : m ≤ b i)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ b i) : ∃ j ≤ i, b j = m := by
  by_cases htwo : m=2
  · exact ⟨0,Nat.zero_le _,b_zero.trans htwo.symm⟩
  by_cases he : b i=m
  · exact ⟨i,le_rfl,he⟩
  by_contra! hn
  have hi0 : i≠0 := by
    intro hz
    subst i; rw [b_zero] at hi; omega
  have hcur := b_eligible hi0
  have hle := greedy_le i m hi0 (by omega) (fun j hj => hn j hj.le) (by
    intro j hj ha
    apply Nat.coprime_of_dvd
    intro p hp hpm hpj
    have hdiv := Nat.dvd_gcd (hs p hp hpm) hpj
    rw [(hcur.2.2 j hj ha).gcd_eq_one] at hdiv
    exact hp.not_dvd_one hdiv)
  omega

end GreedyHex

theorem OMA.solution : OMA.R_oeis_a397826_R1.H2 :=
  GreedyHex.prefixClosure
