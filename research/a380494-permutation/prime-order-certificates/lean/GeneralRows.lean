import WideHistogram
import Rows97

namespace DigitMultiple.Certificate.Extended
open Finset WideHistogram

structure Scope where
  p : ℕ
  cap : ℕ
  gaps : List ℕ
  deriving DecidableEq, Repr

def drivers (z : Scope) : Finset ℕ := (Icc 2 z.cap) \ z.gaps.toFinset

private def key (d n : ℕ) := S n + width*(n%d)

private theorem validKey {d N : ℕ} (hd : 0 < d) (hN : N<10^17) {i : ℕ} (hi : i<N) :
    key d i < width*d := by
  have h := sum_bound (hi.trans hN)
  have hm := Nat.mod_lt i hd
  dsimp [key,width] at *
  omega

private theorem count {d N s : ℕ} (hd : 0 < d) (hN : N < 10^17) (hs : s < width) :
    ((range N).filter (fun i => d∣i ∧ S i=s)).card =
      (aggregate d 17 1 N / base^s) % base := by
  have bN : N+1 < base := by unfold base; omega
  have hK : s < width*d := by dsimp [width] at *; omega
  have he := Histogram.coefficient (key d) (by decide : 2≤base) bN hK (fun _ h => validKey hd hN h)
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
  have ha := correct d 17 1 N hN
  have ha' : aggregate d 17 1 N = total d 1 N % modulus d := by
    change aggregate d 17 1 N % modulus d = _ at ha
    simpa only [aggregate,Nat.mod_mod] using ha
  rw [ha']
  simp only [total, weight, one_mul, key, modulus]

private theorem nohigh (H s cap : ℕ) (low : cap ≤ s) (high : s < width)
    (zero : (H/base^cap) % (base^(width-cap))=0) : (H/base^s) % base=0 := by
  obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero zero
  have m : s = cap + (s-cap) := by omega
  have m' : width-cap = (s-cap)+(width-s) := by omega
  have pos := pow_pos (n:= s-cap) (by decide : 0 < base)
  have hc : H/base^s = base^(width-s)*q := by
    conv_lhs => rw [m,pow_add,←Nat.div_div_eq_div_mul,hq,m',pow_add,mul_assoc,
      Nat.mul_div_cancel_left _ pos]
  rw [hc]
  apply Nat.mod_eq_zero_of_dvd
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : width-s ≠ 0)) _

def checked (z : Scope) (r : TableRow) : Bool :=
  let H := aggregate r.d 17 1 (r.L+1)
  decide (0 < r.d ∧ r.L+1 < 10^17 ∧ 0 < r.V ∧ D r.V=z.p ∧
    (H/base^z.cap) % base^(width-z.cap)=0 ∧
    (z.gaps.all (fun g => decide (g=z.p ∨ (H/base^(g-1))%base=0))) ∧
    (if r.e=0 then r.d∣r.V ∧ r.V≤r.L
      else 1<r.e ∧ r.e≤width ∧ r.e∣r.V ∧ r.V/r.e < (H/base^(r.e-1))%base))

theorem checked_row (z : Scope) (r : TableRow) (h : checked z r = true) :
    Barrier z.p r.d r.L ∧ ∀ y, 0 < y → r.d∣y → y<r.L → D y=z.p ∨ D y∈drivers z := by
  unfold checked at h
  dsimp only at h
  rw [decide_eq_true_eq] at h
  obtain ⟨hd,hL,hV,sumV,hi,gaps,case⟩ := h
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
    have sy : S y ≤ 9*17 := sum_bound (show y<10^17 by omega)
    have nzs : S y≠0 := by
      have hl := Nat.getLast_digit_ne_zero 10 pos.ne'
      have hh := List.le_sum_of_mem (xs:=Nat.digits 10 y)
        (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr pos.ne'))
      unfold S
      omega
    have w : S y < width := by dsimp [width]; omega
    have positive : 0 < (aggregate r.d 17 1 (r.L+1)/base^(S y))%base := by
      rw [←count hd hL w]
      apply card_pos.mpr
      exact ⟨y,mem_filter.mpr ⟨mem_range.mpr (by omega),dv,rfl⟩⟩
    have small : S y < z.cap := by
      by_contra! lb
      have hh := nohigh _ _ _ lb w hi
      omega
    by_cases hq : D y=z.p
    · exact Or.inl hq
    · right
      apply mem_sdiff.mpr
      constructor
      · apply mem_Icc.mpr
        dsimp [D]
        omega
      · intro hgap
        have hh := List.all_eq_true.mp gaps (D y) (List.mem_toFinset.mp hgap)
        have zz := (of_decide_eq_true hh).resolve_left hq
        simp only [D,Nat.add_sub_cancel] at zz
        omega

end DigitMultiple.Certificate.Extended
