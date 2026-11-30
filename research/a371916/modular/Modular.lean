import OMAStatements.S_oeis_a371916

/-!
The zeroless tetranacci sequence was introduced by Bryle Morga in OEIS A371916.
The base statement is credited to @jarrettbranch. This file certifies the exact
period of the residues and its consequence for every putative integer period.
-/
namespace ZerolessTetranacci

open OMA.S_oeis_a371916

private lemma sum_filter_zero (l : List ℕ) : (l.filter (· ≠ 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = 0
    · subst x; simpa using ih
    · simpa [h] using ih

theorem zeroless_mod_nine (n : ℕ) : zeroless n ≡ n [MOD 9] := by
  unfold zeroless
  apply Nat.ModEq.trans _ (Nat.modEq_nine_digits_sum n).symm
  simpa only [show 10 % 9 = 1 by decide, Nat.ofDigits_one, sum_filter_zero] using
    Nat.ofDigits_modEq 10 9 ((Nat.digits 10 n).filter (· ≠ 0))

private def word (i : ZMod 78) : ℕ :=
  (#[1, 1, 1, 1, 4, 7, 4, 7, 4, 4, 1, 7, 7, 1, 7, 4, 1, 4, 7, 7, 1, 1, 7, 7, 7, 4, 7, 7, 7, 7, 1, 4, 1, 4, 1, 1, 7, 4, 4, 7, 4, 1, 7, 1, 4, 4, 7, 7, 4, 4, 4, 1, 4, 4, 4, 4, 7, 1, 7, 1, 7, 7, 4, 1, 1, 4, 1, 7, 4, 7, 1, 1, 4, 4, 1, 1, 1, 7] : Array ℕ)[i.val]!

set_option maxRecDepth 5000 in
private theorem word_rec : ∀ i : ZMod 78,
    word (i+4) = (word i + word (i+1) + word (i+2) + word (i+3)) % 9 := by decide

set_option maxRecDepth 5000 in
private theorem word_origin : ∀ i : ZMod 78,
    word i = 1 → word (i+1) = 1 → word (i+2) = 1 → word (i+3) = 1 → i = 0 := by decide

private theorem a_mod_eq_word (n : ℕ) : a n % 9 = word (n : ZMod 78) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => decide
    | k+4 =>
      have h0 := ih k (by omega)
      have h1 := ih (k+1) (by omega)
      have h2 := ih (k+2) (by omega)
      have h3 := ih (k+3) (by omega)
      rw [a, (zeroless_mod_nine _)]
      push_cast at *
      rw [word_rec]
      have hsum : (a k + a (k+1) + a (k+2) + a (k+3)) % 9 =
          (a k % 9 + a (k+1) % 9 + a (k+2) % 9 + a (k+3) % 9) % 9 := by omega
      rw [hsum, h0, h1, h2, h3]

theorem one_mod_three (n : ℕ) : a n % 3 = 1 := by
  have ht : ∀ i : ZMod 78, word i % 3 = 1 := by decide
  have hw := a_mod_eq_word n
  have hp := ht (n : ZMod 78)
  omega

theorem period_mod_nine (n : ℕ) : a (n+78) ≡ a n [MOD 9] := by
  change a (n+78) % 9 = a n % 9
  rw [a_mod_eq_word, a_mod_eq_word]
  push_cast
  simp only [show (78 : ZMod 78) = 0 by decide, add_zero]

theorem period_dvd_of_eventual_mod_nine {s p : ℕ}
    (h : ∀ n, s ≤ n → a (n+p) ≡ a n [MOD 9]) : 78 ∣ p := by
  let n := 78 * (s+1)
  have hn : s ≤ n := by dsimp [n]; omega
  have zeroCast : (n : ZMod 78) = 0 := by simp [n, show (78 : ZMod 78) = 0 by decide]
  have heq (j : ℕ) : word ((p : ZMod 78) + (j : ZMod 78)) = word (j : ZMod 78) := by
    have hc : a (n+j+p) % 9 = a (n+j) % 9 := h (n+j) (by omega)
    rw [a_mod_eq_word, a_mod_eq_word] at hc
    push_cast at hc
    simpa [zeroCast, add_comm] using hc
  have hw : (p : ZMod 78) = 0 := word_origin _
    (by simpa [show word 0 = 1 by decide] using heq 0)
    (by simpa [show word 1 = 1 by decide] using heq 1)
    (by simpa [show word 2 = 1 by decide] using heq 2)
    (by simpa [show word 3 = 1 by decide] using heq 3)
  exact (ZMod.natCast_eq_zero_iff p 78).mp hw

theorem period_dvd_of_eventual {s p : ℕ} (h : ∀ n, s ≤ n → a (n+p) = a n) : 78 ∣ p :=
  period_dvd_of_eventual_mod_nine (fun n hn => (h n hn) ▸ Nat.ModEq.refl _)

#print axioms period_dvd_of_eventual
#print axioms period_mod_nine
end ZerolessTetranacci
