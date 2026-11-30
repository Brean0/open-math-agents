import OMAStatements.S_oeis_a397826

/-!
# Every prime power occurs in A397826

Source: https://oeis.org/A397826
Credit: @Brean0

If a positive prime power were missing, every sufficiently late term would
exceed it and be coprime to its base. A distant ring start avoids all of the
finitely many earlier cells; the power is then an eligible smaller choice.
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

namespace GreedyHex
open OMA.S_oeis_a397826

lemma ring_length (r : ℕ) : (ringMoves (r + 1)).length = 6 * (r + 1) := by
  simp [ringMoves]
  omega

lemma ring_displacement (r : ℕ) : (ringMoves (r + 1)).sum = (1, -1) := by
  ext <;> simp [ringMoves, List.sum_replicate] <;> ring

lemma moves_succ (r : ℕ) : moves (r + 1) = moves r ++ ringMoves (r + 1) := by
  simp [moves, List.range_succ]

lemma enough_steps (r : ℕ) : r < (moves r).length := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [moves_succ, List.length_append, ring_length]
    omega

lemma moves_extend (r m : ℕ) :
    ∃ tail, moves (r + m) = moves r ++ tail := by
  induction m with
  | zero => exact ⟨[], by simp⟩
  | succ m ih =>
    obtain ⟨tail, ht⟩ := ih
    exact ⟨tail ++ ringMoves (r + m + 1), by rw [← List.append_assoc, ← ht, ← moves_succ, Nat.add_assoc]⟩

lemma pos_ring_start (r : ℕ) : pos (moves r).length = ((r : ℤ) + 1, -(r : ℤ)) := by
  have head : (moves (moves r).length).take (moves r).length = moves r := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (enough_steps r).le
    obtain ⟨tail, ht⟩ := moves_extend r m
    rw [← hm] at ht
    rw [ht, List.take_left]
  unfold pos
  rw [head]
  clear head
  induction r with
  | zero => simp [moves]
  | succ r ih =>
    rw [moves_succ, List.sum_append, ih, ring_displacement]
    ext <;> simp
    ring

lemma adjacent_horizontal {c d : ℤ × ℤ} (h : Adj c d) : d.1 ≤ c.1 + 1 := by
  simp [Adj] at h
  omega

/-- There is a later spiral site whose neighbors avoid every site indexed below K. -/
theorem spiral_escape (K : ℕ) : ∃ n : ℕ, K < n ∧ ∀ j < K, ¬ Adj (pos j) (pos n) := by
  let M := (Finset.range K).sup fun j => (pos j).1.toNat
  let r := K + M + 2
  refine ⟨(moves r).length, ?_, ?_⟩
  · have h := enough_steps r
    dsimp [r] at h ⊢
    omega
  · intro j hj adj
    have bound : (pos j).1.toNat ≤ M := Finset.le_sup (f := fun i => (pos i).1.toNat)
      (Finset.mem_range.mpr hj)
    have h := adjacent_horizontal adj
    rw [pos_ring_start] at h
    change (r : ℤ) + 1 ≤ (pos j).1 + 1 at h
    dsimp [r] at h
    omega

end GreedyHex

namespace GreedyHex
open OMA.S_oeis_a397826 Filter

/-- Every positive power of every prime occurs in the greedy hexagonal sequence. -/
theorem prime_power_occurs (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    ∃ i : ℕ, b i = p ^ e := by
  have hpow : 2 ≤ p ^ e := by
    exact hp.two_le.trans (Nat.le_self_pow he.ne' p)
  by_cases htwo : p ^ e = 2
  · exact ⟨0, b_zero.trans htwo.symm⟩
  by_contra! missing
  have eventually_large : ∀ᶠ i in atTop, p ^ e < b i :=
    b_injective.nat_tendsto_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨N, large⟩ := eventually_atTop.mp eventually_large
  have late (j : ℕ) (hj : N ≤ j) : ¬ p ∣ b j := by
    intro hd
    obtain ⟨i, _, eq⟩ := prefixClosure j (p ^ e) hpow (large j hj).le (by
      intro q hq div
      have eqp := (Nat.dvd_prime_two_le hp hq.two_le).mp (hq.dvd_of_dvd_pow div)
      exact eqp ▸ hd)
    exact missing i eq
  obtain ⟨n, hn, escape⟩ := spiral_escape N
  have minbound := greedy_le n (p ^ e) (by omega) (by omega) (fun i _ => missing i) (by
    intro j _ adj
    have hj : N ≤ j := le_of_not_gt (fun h => escape j h adj)
    exact ((hp.coprime_iff_not_dvd.mpr (late j hj)).pow_left e))
  exact (large n hn.le).not_ge minbound

end GreedyHex
