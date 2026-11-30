import OMAStatements.S_mo_498751

-- Problem: https://lefttosolve.com/p/mo-498751
-- Credit: @Brean0

/-
Strict local minima within each sampled residue-class branch of the rational
approximation plot in MathOverflow 498751. Denominators start at 2 because the
numerator is required to be strictly between zero and the denominator.
-/
namespace Approximation498751

def nearest (b : ℕ) := min (b-1) ((827*b+495)/991)
def err (b : ℕ) : ℕ := (991*nearest b-827*b)+(827*b-991*nearest b)
def circular (r : ℕ) : ℕ := min ((827*r)%991) (991-(827*r)%991)

theorem nearest_valid (b : ℕ) (hb : 2 ≤ b) : 0 < nearest b ∧ nearest b < b := by
  unfold nearest
  omega

theorem nearest_optimal (b a : ℕ) (hb : 2 ≤ b) (_ha : 0 < a) (hab : a < b) :
    err b ≤ (991*a-827*b)+(827*b-991*a) := by
  unfold err nearest
  by_cases h : 827*b+495 < 991*b
  · have hi : (827*b+495)/991 ≤ b-1 := by omega
    rw [min_eq_right hi]
    rcases lt_trichotomy a ((827*b+495)/991) with h|h|h <;> omega
  · have hi : b-1 ≤ (827*b+495)/991 := by omega
    rw [min_eq_left hi]
    omega

theorem err_eq {b : ℕ} (hb : 4 ≤ b) : err b = circular (b%991) := by
  unfold err nearest circular
  rw [Nat.mul_mod_mod]
  have wide : (827*b+495)/991 ≤ b-1 := by omega
  rw [min_eq_right wide]
  generalize 827*b = t
  have h := Nat.mod_add_div t 991
  by_cases hr : t%991 ≤ 495
  · have hx : (t+495)/991=t/991 := by omega
    rw [hx]
    omega
  · have hx : (t+495)/991=t/991+1 := by omega
    rw [hx,Nat.mul_add]
    omega

def residue (b : ℕ) : Bool :=
  (b%991) ∈ ([0,139,284,423,568,707,852] : List ℕ)

def strictMinimum (b : ℕ) : Prop :=
  err b * (b-6) < err (b-6) * b ∧ err b * (b+6) < err (b+6) * b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
lemma residue_table : ∀ r : Fin 991,
    ((circular r ≤ circular ((r.val+985)%991) ∧
      circular r < circular ((r.val+6)%991)) ↔ residue r = true) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
lemma initial : ∀ b : Fin 3001, 8 ≤ b.val →
    ((err b * (b.val-6) < err (b.val-6)*b ∧
      err b * (b.val+6) < err (b.val+6)*b) ↔ residue b = true) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem local_minima (b : ℕ) (hb : 8 ≤ b) : strictMinimum b ↔ residue b = true := by
  by_cases hsmall : b ≤ 3000
  · exact initial ⟨b,by omega⟩ hb
  let r : Fin 991 := ⟨b%991,Nat.mod_lt _ (by decide)⟩
  let w := circular r.val
  let u := circular ((r.val+985)%991)
  let v := circular ((r.val+6)%991)
  have he : err b = w := err_eq (by omega)
  have hu : err (b-6) = u := by
    rw [err_eq (by omega)]
    congr 1
    change (b-6)%991 = ((b%991)+985)%991
    omega
  have hv : err (b+6) = v := by
    rw [err_eq (by omega)]
    congr 1
    change (b+6)%991 = ((b%991)+6)%991
    omega
  have hw : w ≤ 495 := by dsimp [w,circular]; omega
  have hw' : 6*w < b := by omega
  have distinct : w = 0 → u ≠ 0 := by
    have all : ∀ i : Fin 991, circular i.val = 0 → circular ((i.val+985)%991) ≠ 0 := by decide +kernel
    exact all r
  have smallleft : w*(b-6) < u*b ↔ w ≤ u := by
    have hsplit : w*(b-6)+6*w = w*b := by
      rw [mul_comm 6 w,← Nat.mul_add,show b-6+6=b by omega]
    constructor
    · intro h
      by_contra! bad
      have hmin := Nat.mul_le_mul_right b (show u+1 ≤ w by omega)
      rw [Nat.add_mul,one_mul] at hmin
      omega
    · intro h
      by_cases zero : w=0
      · rw [zero,zero_mul]
        exact Nat.mul_pos (Nat.pos_of_ne_zero (distinct zero)) (by omega)
      · have bound := Nat.mul_le_mul_right b h
        omega
  have smallright : w*(b+6) < v*b ↔ w < v := by
    rw [Nat.mul_add,mul_comm w 6]
    constructor
    · intro h
      by_contra! bad
      have := Nat.mul_le_mul_right b bad
      omega
    · intro h
      have bound := Nat.mul_le_mul_right b (show w+1 ≤ v by omega)
      rw [Nat.add_mul,one_mul] at bound
      omega
  have hres : residue r = residue b := by simp [residue,r]
  unfold strictMinimum
  rw [he,hu,hv,smallleft,smallright,← hres]
  exact residue_table r

end Approximation498751

namespace Approximation498751
open OMA.S_mo_498751

lemma gap_eq (b : ℕ) (hb : 2 ≤ b) : gap b = Approximation498751.err b := by
  unfold gap
  rw [dif_pos (show 1 < b by omega)]
  apply Nat.le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_Ico.mpr (nearest_valid b hb))
  · apply Finset.le_inf'
    intro a ha
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_Ico.mp ha
    exact nearest_optimal b a hb ha₁ ha₂

lemma branch_norm (b : ℕ) :
    ‖((5*((b%6:ℕ):ℝ)/6+7*(b:ℝ)/(6*991) : ℝ) : UnitAddCircle)‖ =
      (circular (b%991):ℝ) / 991 := by
  let x : ℝ := 5*((b%6:ℕ):ℝ)/6+7*(b:ℝ)/(6*991)
  have hb : ((b%6:ℕ):ℝ) + 6 * ((b/6:ℕ):ℝ) = b := by
    exact_mod_cast Nat.mod_add_div b 6
  have hrep : (((827*b:ℕ):ℝ)/((991:ℕ):ℝ)) = x + ((5*(b/6):ℕ):ℝ) := by
    dsimp [x]; push_cast; linarith
  have h := abs_sub_round_div_natCast_eq (α := ℝ) (m := 827*b) (n := 991)
  rw [hrep,round_add_natCast,Int.cast_add,Int.cast_natCast] at h
  rw [show x + ↑(5*(b/6)) - (↑(round x)+↑(5*(b/6))) = x-↑(round x) by ring] at h
  change ‖(x : UnitAddCircle)‖ = _
  rw [UnitAddCircle.norm_eq]
  simpa only [circular,Nat.mul_mod_mod,Nat.cast_ofNat] using h

lemma branch_agrees (b : ℕ) (hb : 2 ≤ b) :
    OMA.S_mo_498751.err b = branch ⟨b%6,Nat.mod_lt _ (by decide)⟩ b := by
  unfold OMA.S_mo_498751.err branch
  rw [gap_eq b hb,branch_norm]
  by_cases small : b ≤ 6
  · interval_cases b <;> norm_num [Approximation498751.err,nearest,circular]
  have big : (7 : ℝ) ≤ b := by exact_mod_cast (show 7 ≤ b by omega)
  have nonneg : (0:ℝ) ≤ (circular (b%991):ℝ)/991 := by positivity
  rw [max_eq_left (by linarith : 1-164*(b:ℝ)/991 ≤ (circular (b%991):ℝ)/991),
      err_eq (by omega)]
  ring

lemma compare_err {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) :
    OMA.S_mo_498751.err b < OMA.S_mo_498751.err c ↔
    Approximation498751.err b * c < Approximation498751.err c * b := by
  unfold OMA.S_mo_498751.err
  rw [gap_eq b hb,gap_eq c hc,div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    have h' : (Approximation498751.err b:ℝ)*c < (Approximation498751.err c:ℝ)*b := by
      linarith
    exact_mod_cast h'
  · intro h
    have h' : (Approximation498751.err b:ℝ)*c < (Approximation498751.err c:ℝ)*b := by
      exact_mod_cast h
    linarith

end Approximation498751

open OMA.S_mo_498751 in
theorem OMA.solution : type_of% @OMA.S_mo_498751.main := by
  refine ⟨?_,Approximation498751.branch_agrees,?_⟩
  · intro r
    unfold branch
    apply ContinuousOn.div
    · apply Continuous.continuousOn
      fun_prop
    · exact continuous_id.continuousOn
    · intro x hx
      exact (Set.mem_Ioi.mp hx).ne'
  · intro b hb
    unfold localMinimum
    rw [Approximation498751.compare_err (by omega) (by omega),
        Approximation498751.compare_err (by omega) (by omega)]
    exact (Approximation498751.local_minima b hb).trans (by simp [Approximation498751.residue])

