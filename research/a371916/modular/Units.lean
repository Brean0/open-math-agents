import Modular

namespace ZerolessTetranacci

open OMA.S_oeis_a371916

theorem zeroless_units {n : ℕ} (h : n % 10 ≠ 0) : zeroless n % 10 = n % 10 := by
  have hn : n ≠ 0 := by omega
  rw [zeroless, Nat.digits_eq_cons_digits_div (by decide) hn, List.filter_cons_of_pos (by simpa using h),
    Nat.ofDigits_cons]
  omega

-- The four decimal unit digits here are stored in chronological order.
private def hit : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | t+1, a, b, c, d =>
    let e := (a+b+c+d) % 10
    e == 0 || hit t b c d e

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem all_hit : ∀ a b c d : Fin 9, hit 71 (a.val+1) (b.val+1) (c.val+1) (d.val+1) = true := by
  decide

private theorem sharp_units : hit 70 1 7 9 7 = false := by decide

private theorem units_nonzero_of_positive (n : ℕ) (hn : zeroless n ≠ 0) :
    zeroless n % 10 ≠ 0 := by
  unfold zeroless at *
  generalize hf : (Nat.digits 10 n).filter (· ≠ 0) = l at hn ⊢
  cases l with
  | nil => contradiction
  | cons x xs =>
    have hx : x ∈ (Nat.digits 10 n).filter (· ≠ 0) := by
      rw [hf]
      exact List.mem_cons_self
    have hm := List.mem_filter.mp hx
    have hpos : x ≠ 0 := by simpa using hm.2
    have hlt : x < 10 := Nat.digits_lt_base (by decide) hm.1
    rw [Nat.ofDigits_cons]
    omega

def units (i : ℕ) := a i % 10

theorem units_nonzero (n : ℕ) : units n ≠ 0 := by
  match n with
  | 0 | 1 | 2 | 3 => decide
  | n+4 =>
    have h := one_mod_three (n+4)
    have ha : a (n+4) ≠ 0 := by omega
    exact units_nonzero_of_positive _ ha

def raw (n : ℕ) := a n + a (n+1) + a (n+2) + a (n+3)

private theorem units_model_sound (t n : ℕ)
    (h : hit t (units n) (units (n+1)) (units (n+2)) (units (n+3)) = true) :
    ∃ j < t, raw (n+j) % 10 = 0 := by
  induction t generalizing n with
  | zero => contradiction
  | succ t ih =>
    by_cases he : raw n % 10 = 0
    · exact ⟨0, by omega, by simpa using he⟩
    · have hr : (units n + units (n+1) + units (n+2) + units (n+3)) % 10 = raw n % 10 := by
        unfold raw units
        omega
      have hv : units (n+4) = raw n % 10 := zeroless_units he
      simp only [hit, hr, beq_iff_eq, he, Bool.or_eq_true, false_or] at h
      have ht : hit t (units (n+1)) (units (n+2)) (units (n+3)) (units (n+4)) = true := by
        rwa [hv]
      obtain ⟨j, hj, hj'⟩ := ih (n+1) ht
      exact ⟨j+1, by omega, by simpa only [show n+(j+1) = n+1+j by omega] using hj'⟩

/-- A raw four-term sum divisible by ten occurs in every 71 consecutive transitions. -/
theorem trailing_zero_in_every_71 (n : ℕ) : ∃ j < 71, raw (n+j) % 10 = 0 := by
  let digit (k : ℕ) : Fin 9 := ⟨units k - 1, by dsimp [units]; omega⟩
  have hd (k : ℕ) : (digit k).val + 1 = units k := by
    have hk := units_nonzero k
    dsimp [digit]
    omega
  apply units_model_sound
  simpa only [hd] using all_hit (digit n) (digit (n+1)) (digit (n+2)) (digit (n+3))

#print axioms trailing_zero_in_every_71
end ZerolessTetranacci
