import Histogram
import Coefficient

namespace DigitMultiple.Certificate
open Finset Histogram

def drivers97 : Finset ℕ := (Icc 2 100).erase 97

private def key (d n : ℕ) := S n + width*(n%d)

private theorem validKey {d N : ℕ} (hd : 0 < d) (hN : N<10^14) {i : ℕ} (hi : i<N) :
    key d i < width*d := by
  have h := sum_bound (hi.trans hN)
  have hm := Nat.mod_lt i hd
  dsimp [key,width] at *
  omega

private theorem count {d N s : ℕ} (hd : 0 < d) (hN : N < 10^14) (hs : s < width) :
    ((range N).filter (fun i => d∣i ∧ S i=s)).card =
      (aggregate d 14 1 N / base^s) % base := by
  have bN : N+1 < base := by unfold base; omega
  have hK : s < width*d := by dsimp [width] at *; omega
  have he := coefficient (key d) (by decide : 2≤base) bN hK (fun _ h => validKey hd hN h)
  have hf : (range N).filter (fun i => d∣i ∧ S i=s) =
      (range N).filter (fun i => key d i=s) := by
    ext i
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨hi,div,ds⟩
      exact ⟨hi,by simp [key,Nat.mod_eq_zero_of_dvd div,ds]⟩
    · rintro ⟨hi,eq⟩
      dsimp [key,width] at eq
      dsimp [width] at hs
      have r : i%d=0 := by omega
      exact ⟨hi,Nat.dvd_of_mod_eq_zero r,by simpa [r] using eq⟩
  rw [hf,he]
  have ha := correct d 14 1 N hN
  have ha' : aggregate d 14 1 N = total d 1 N % modulus d := by
    change aggregate d 14 1 N % modulus d = _ at ha
    simpa only [aggregate,Nat.mod_mod] using ha
  rw [ha']
  simp only [total, weight, one_mul, key, modulus]

private theorem nohigh (H s : ℕ) (low : 100 ≤ s) (high : s < width)
    (zero : (H/base^100) % (base^28)=0) : (H/base^s) % base=0 := by
  obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero zero
  have m : s = 100 + (s-100) := by omega
  have m' : 28 = (s-100)+(128-s) := by dsimp [width] at high; omega
  have pos := pow_pos (n:= s-100) (by decide : 0 < base)
  have hc : H/base^s = base^(128-s)*q := by
    conv_lhs => rw [m,pow_add,←Nat.div_div_eq_div_mul,hq,m',pow_add,mul_assoc,
      Nat.mul_div_cancel_left _ pos]
  rw [hc]
  apply Nat.mod_eq_zero_of_dvd
  apply dvd_mul_of_dvd_left _ _
  apply dvd_pow_self
  dsimp [width] at high
  omega

structure TableRow where
  d : ℕ
  L : ℕ
  e : ℕ
  V : ℕ
  deriving DecidableEq, Repr

def checked (r : TableRow) : Bool :=
  let H := aggregate r.d 14 1 (r.L+1)
  decide (0 < r.d ∧ r.L+1 < 10^14 ∧ 0 < r.V ∧ D r.V=97 ∧
    (H/base^100) % base^28=0 ∧
    (if r.e=0 then r.d∣r.V ∧ r.V≤r.L
      else 1<r.e ∧ r.e≤width ∧ r.e∣r.V ∧ r.V/r.e < (H/base^(r.e-1))%base))

theorem checked_row (r : TableRow) (h : checked r=true) :
    Barrier 97 r.d r.L ∧ ∀ y, 0 < y → r.d∣y → y<r.L → D y=97 ∨ D y∈drivers97 := by
  unfold checked at h
  dsimp only at h
  rw [decide_eq_true_eq] at h
  obtain ⟨hd,hL,hV,sumV,hi,case⟩ := h
  constructor
  · by_cases he : r.e=0
    · rw [if_pos he] at case
      exact .direct hV case.1 case.2 sumV
    · rw [if_neg he] at case
      obtain ⟨he',heW,div,many⟩ := case
      let B := (range (r.L+1)).filter (fun i => r.d∣i ∧ S i = r.e-1)
      apply Barrier.via B (by omega : 0 < r.e) hV div sumV
      · intro y hy
        obtain ⟨lt,dv,sm⟩ := mem_filter.mp hy
        have le := mem_range.mp lt
        have nz : 0 < y := by
          by_contra! z
          have yz : y=0 := by omega
          have zs : S y=0 := by simp [yz,S]
          omega
        exact ⟨nz,dv,by omega,by dsimp [D]; omega⟩
      · exact many.trans_eq (count hd hL (s:=r.e-1) (by omega)).symm
  · intro y pos dv hy
    have sy : S y ≤ 9*14 := sum_bound (show y<10^14 by omega)
    have nzs : S y≠0 := by
      have hl := Nat.getLast_digit_ne_zero 10 pos.ne'
      have hh := List.le_sum_of_mem (xs:=Nat.digits 10 y)
        (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr pos.ne'))
      unfold S
      omega
    have small : S y<100 := by
      by_contra! lb
      have w : S y<width := by dsimp [width]; omega
      have hh := (count hd hL (s:=S y) w).trans (nohigh _ _ lb w hi)
      have yy : y ∈ (range (r.L+1)).filter (fun i => r.d∣i ∧ S i = S y) :=
        mem_filter.mpr ⟨mem_range.mpr (by omega),dv,rfl⟩
      have := card_pos.mpr ⟨y,yy⟩
      omega
    by_cases hq : D y=97
    · exact Or.inl hq
    · exact Or.inr (by simp only [drivers97,mem_erase,mem_Icc]; dsimp [D] at *; omega)

end DigitMultiple.Certificate
