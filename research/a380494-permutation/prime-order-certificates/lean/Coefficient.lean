import Mathlib

namespace DigitMultiple.Certificate.Histogram
open Finset

/-- A sum of powers of the packing base records the multiplicity of each exponent.
The extra unit of headroom also makes the cyclic modulus transparent. -/
theorem coefficient {N B K s : ℕ} (f : ℕ → ℕ) (hb : 2 ≤ B) (hN : N+1 < B)
    (hs : s < K) (hf : ∀ i < N, f i < K) :
    ((range N).filter (fun i => f i = s)).card =
      (((∑ i ∈ range N, B^(f i)) % (B^K-1)) / B^s) % B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have pos (j : ℕ) : 0 < B^j := pow_pos (by omega) _
  have maxSum : (∑ i ∈ range N, B^(f i)) ≤ N * B^k := by
    calc
      _ ≤ ∑ _i ∈ range N, B^k := by
        apply sum_le_sum
        intro i hi
        have := hf i (mem_range.mp hi)
        exact Nat.pow_le_pow_right (by omega) (by omega)
      _ = _ := by simp
  have cap : N * B^k + 1 < B^k * B := by
    calc
      _ ≤ (N+1) * B^k := by rw [Nat.add_mul]; have := pos k; omega
      _ < B * B^k := Nat.mul_lt_mul_of_pos_right hN (pos k)
      _ = _ := Nat.mul_comm _ _
  have small : (∑ i ∈ range N, B^(f i)) < B^k * B - 1 := by omega
  rw [pow_succ, Nat.mod_eq_of_lt small]
  let low (i : ℕ) := if f i < s then B^(f i) else 0
  let mid (i : ℕ) := if f i = s then 1 else 0
  let high (i : ℕ) := if s < f i then B^(f i-(s+1)) else 0
  have each (i : ℕ) : B^(f i) = low i + B^s * (mid i + B * high i) := by
    rcases lt_trichotomy (f i) s with h|h|h
    · simp [low,mid,high,h, h.ne,not_lt.mpr h.le]
    · simp [low,mid,high,h]
    · simp only [low, mid, high, if_pos h, if_neg (not_lt.mpr h.le), if_neg h.ne',
        zero_add]
      have eq : f i = s+1+(f i-(s+1)) := by omega
      conv_lhs => rw [eq,pow_add,pow_succ]
      ring
  have splitSum : (∑ i ∈ range N, B^(f i)) =
      (∑ i ∈ range N, low i) + B^s * ((∑ i ∈ range N, mid i) + B*(∑ i ∈ range N, high i)) := by
    simp only [each, sum_add_distrib, ←mul_sum]
  have lowLt : (∑ i ∈ range N, low i) < B^s := by
    cases s with
    | zero => simp [low]
    | succ t =>
      calc
        _ ≤ ∑ _i ∈ range N, B^t := by
          apply sum_le_sum
          intro i hi
          simp only [low]
          split
          · exact Nat.pow_le_pow_right (by omega) (by omega)
          · omega
        _ = N*B^t := by simp
        _ < B*B^t := Nat.mul_lt_mul_of_pos_right (by omega) (pos t)
        _ = B^(t+1) := by rw [pow_succ,mul_comm]
  have midEq : (∑ i ∈ range N, mid i) = ((range N).filter (fun i => f i = s)).card := by
    simp [mid]
  have midLt : ((range N).filter (fun i => f i = s)).card < B := by
    have h := card_filter_le (range N) (fun i => f i = s)
    simp only [card_range] at h
    omega
  rw [splitSum, Nat.add_mul_div_left _ _ (pos s),
    Nat.div_eq_of_lt lowLt, zero_add, midEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt midLt]

#print axioms coefficient
end DigitMultiple.Certificate.Histogram
