import Certificate
import Mathlib.Algebra.BigOperators.ModEq

/-! The same packed decimal recurrence as the 97 certificate, with capacity for
17 decimal digits and digit sums through 153. -/
namespace DigitMultiple.Certificate.WideHistogram
open Finset

def base : ℕ := 2^60
def width : ℕ := 160
def modulus (d : ℕ) := base^(width*d)-1
def weight (d t n : ℕ) := base^(S n + width*((t*n)%d))
def total (d t N : ℕ) := ∑ n ∈ range N, weight d t n

private theorem wrap (d n : ℕ) :
    base^(width*(n%d)) ≡ base^(width*n) [MOD modulus d] := by
  have hb : 0 < base ^ (width*d) := pow_pos (by decide : 0 < base) _
  have h : base^(width*d) ≡ 1 [MOD modulus d] := by
    exact (Nat.modEq_of_dvd' hb (dvd_refl (modulus d))).symm
  have hpow := (h.pow (n/d)).symm
  simp only [one_pow,←pow_mul] at hpow
  have h' := hpow.mul_left (base ^ (width*(n%d)))
  rw [mul_one,←pow_add] at h'
  convert h' using 1
  have he := Nat.mod_add_div n d
  rw [mul_assoc width d,←Nat.mul_add,he]

private theorem weight_decimal (d t n z : ℕ) (hz : z<10) :
    weight d t (10*n+z) ≡ weight d (10*t) n * weight d t z [MOD modulus d] := by
  have su : S (10*n+z) = S n+z := by rw [add_comm,sum_low hz,add_comm]
  have sz : S z=z := by simpa [S] using (sum_low hz 0)
  calc
    _ = base^(S n+z) * base^(width*((t*(10*n+z))%d)) := by rw [weight,su,pow_add]
    _ ≡ base ^ (S n + z) * base ^ (width * (t*(10*n+z))) [MOD modulus d] :=
      (wrap d _).mul_left _
    _ = (base^(S n)*base^(width*((10*t)*n)))*(base^z*base^(width*(t*z))) := by
      simp only [←pow_add]; congr 1; ring
    _ ≡ (base^(S n)*base^(width*((10*t*n)%d)))*(base^z*base^(width*((t*z)%d))) [MOD modulus d] :=
      ((wrap d _).symm.mul_left _).mul ((wrap d _).symm.mul_left _)
    _ = _ := by simp only [weight,sz,pow_add]

private theorem expanded (u v : ℕ) (f : ℕ → ℕ) :
    (∑ n ∈ range (10*u+v), f n) =
      (∑ n ∈ range u, ∑ z ∈ range 10, f (10*n+z)) +
      ∑ z ∈ range v, f (10*u+z) := by
  rw [sum_range_add]
  congr 1
  induction u with
  | zero => simp
  | succ u ih => rw [Nat.mul_succ, sum_range_add,ih,sum_range_succ (n:=u)]

def digitsWeight (d t v : ℕ) : ℕ := ∑ z ∈ range v, weight d t z
def aggregate (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, t, N =>
    ((aggregate d k ((10*t)%d) (N/10)) * digitsWeight d t 10 +
      weight d ((10*t)%d) (N/10) * digitsWeight d t (N%10)) % modulus d

theorem correct (d : ℕ) (k t N : ℕ) (bound : N < 10^k) :
    aggregate d k t N ≡ total d t N [MOD modulus d] := by
  induction k generalizing N t with
  | zero => have hn : N = 0 := by simpa using bound
            simp [hn,aggregate,total,Nat.ModEq]
  | succ k ih =>
    have small : N/10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using bound)
    have wt (y : ℕ) : weight d ((10*t)%d) y = weight d (10*t) y := by
      simp [weight,Nat.mod_mul_mod]
    have wh : total d ((10*t)%d) (N/10) = total d (10*t) (N/10) := by
      simp only [total,wt]
    have ind := ih ((10*t)%d) (N/10) small
    rw [wh] at ind
    rw [aggregate]
    apply (Nat.mod_modEq _ _).trans
    rw [wt]
    apply ((ind.mul_right _).add (Nat.ModEq.refl _)) |>.trans
    have nsplit : 10 * (N/10) + N%10 = N := by omega
    unfold total
    conv_rhs => rw [←nsplit,expanded]
    apply Nat.ModEq.add
    · rw [sum_mul]
      apply Nat.ModEq.sum
      intro n hn
      rw [digitsWeight,mul_sum]
      apply Nat.ModEq.sum
      intro z hz
      exact (weight_decimal d t n z (mem_range.mp hz)).symm
    · rw [digitsWeight,mul_sum]
      apply Nat.ModEq.sum
      intro z hz
      exact (weight_decimal d t _ z (lt_trans (mem_range.mp hz) (Nat.mod_lt _ (by decide)))).symm

end DigitMultiple.Certificate.WideHistogram
