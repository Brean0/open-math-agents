import OMAStatements.S_oeis_a341037

/-!
# A forced predecessor in OEIS A341037

Source: OEIS A341037, conjectured to permute the positive integers.
Credit: @Brean0.
-/

namespace DecimalRemainders
open OMA.S_oeis_a341037

private theorem place_ge_ten (y : ℕ) (hy : 0 < y) : 10 ≤ 10^(Nat.digits 10 y).length := by
  rw [Nat.length_digits 10 y (by decide) (by omega), pow_succ]
  have h : 0 < 10 ^ Nat.log 10 y := by positivity
  omega

/-- A destination's entire set of possible predecessors is determined by its decimal length. -/
theorem legal_iff (x y : ℕ) (hy : 0 < y) :
    concat x y % (x+y) = x ↔ x+y ∣ y*(10^(Nat.digits 10 y).length-2) := by
  let w := 10^(Nat.digits 10 y).length-2
  have hpow : 10^(Nat.digits 10 y).length = w+2 := by
    dsimp [w]; have := place_ge_ten y hy; omega
  have equal : concat x y = x + ((x+y)+x*w) := by
    unfold concat
    rw [hpow]
    ring
  have hrem : x % (x+y) = x := Nat.mod_eq_of_lt (by omega)
  change _ ↔ x+y ∣ y*w
  calc
    concat x y % (x+y) = x ↔ x ≡ concat x y [MOD x+y] := by
      unfold Nat.ModEq
      rw [hrem, eq_comm]
    _ ↔ x+y ∣ (x+y)+x*w := by
      rw [equal, Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    _ ↔ x+y ∣ x*w := (Nat.dvd_add_iff_right (dvd_refl _)).symm
    _ ↔ x+y ∣ y*w := by
      have both : x+y ∣ x*w+y*w := by rw [← Nat.add_mul]; exact dvd_mul_right _ _
      exact ⟨fun h => (Nat.dvd_add_iff_right h).2 both,
             fun h => (Nat.dvd_add_iff_left h).2 both⟩

/-- The largest possible predecessor of m. -/
def forcing (m : ℕ) := m*(10^(Nat.digits 10 m).length-3)

theorem le_forcing (x m : ℕ) (hm : 0 < m) (h : concat x m % (x+m) = x) :
    x ≤ forcing m := by
  have hpow := place_ge_ten m hm
  have hp : 0 < m*(10^(Nat.digits 10 m).length-2) := Nat.mul_pos hm (by omega)
  have bound := Nat.le_of_dvd hp ((legal_iff x m hm).1 h)
  have split : 10^(Nat.digits 10 m).length-2 = (10^(Nat.digits 10 m).length-3)+1 := by omega
  rw [split, Nat.mul_add, Nat.mul_one] at bound
  unfold forcing; omega

theorem forcing_legal (m : ℕ) (hm : 0 < m) : concat (forcing m) m % (forcing m+m) = forcing m := by
  apply (legal_iff _ m hm).2
  have hpow := place_ge_ten m hm
  have hs : 10^(Nat.digits 10 m).length-2 = (10^(Nat.digits 10 m).length-3)+1 := by omega
  rw [hs,Nat.mul_add,Nat.mul_one,forcing]

theorem forcing_strict {a b : ℕ} (ha : 0 < a) (hab : a < b) : forcing a < forcing b := by
  have hd := Nat.le_length_digits_le 10 a b hab.le
  have he := Nat.pow_le_pow_right (by decide : 0 < 10) hd
  have hq := place_ge_ten a ha
  unfold forcing
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hab (by omega))
    (Nat.mul_le_mul_left b (Nat.sub_le_sub_right he 3))

/-- If m is unused when its largest predecessor is reached, the next selection is exactly m. -/
theorem next_forced (L : List ℕ) (m : ℕ) (hm : 0 < m)
    (hL : L.getLastD 0 = forcing m) (unused : m ∉ L) : next L = m := by
  let S := {k : ℕ | 1 ≤ k ∧ k ∉ L ∧ concat (L.getLastD 0) k % (L.getLastD 0+k) = L.getLastD 0}
  have hin : m ∈ S := ⟨hm, unused, hL ▸ forcing_legal m hm⟩
  change sInf S = m
  apply Nat.le_antisymm (Nat.sInf_le hin)
  have hs := Nat.sInf_mem (s:=S) ⟨m,hin⟩
  change 1 ≤ sInf S ∧ _ ∧ _ at hs
  by_contra! lt
  have upper := le_forcing _ _ hs.1 hs.2.2
  rw [hL] at upper
  exact (not_lt_of_ge upper) (forcing_strict hs.1 lt)

/-- From every x there are arbitrarily large distinct legal successors. -/
theorem arbitrarily_large (x M : ℕ) : ∃ y > M, concat x y % (x+y) = x := by
  let t := x+M+3
  let B := 10^t
  have hb : t < B := Nat.lt_pow_self (by decide)
  let y := 10*B-(x+2)
  have low : B ≤ y := by dsimp [y,t] at *; omega
  have up : y < 10*B := by dsimp [y,t] at *; omega
  have pos : 0 < y := by dsimp [t] at hb; omega
  have digits : (Nat.digits 10 y).length = t+1 := by
    rw [Nat.length_digits 10 y (by decide) pos.ne']
    congr 1
    exact Nat.log_eq_of_pow_le_of_lt_pow low (by simpa [B,pow_succ,Nat.mul_comm] using up)
  refine ⟨y,by dsimp [t] at hb; omega, (legal_iff _ _ pos).2 ?_⟩
  have he : x+y = 10^(Nat.digits 10 y).length-2 := by
    rw [digits,pow_succ]
    change x+y = B*10-2
    dsimp [y]; dsimp [t] at hb; omega
  rw [← he]
  exact dvd_mul_left _ _

private theorem mem_hits {m : ℕ} (j : ℕ) (h : m ∈ terms j) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  induction j with
  | zero =>
    have hm : m = 1 := by simpa [terms] using h
    exact ⟨1,by decide,by simp [hm,a,terms]⟩
  | succ j ih =>
    rw [terms,List.mem_append] at h
    rcases h with old | new
    · exact ih old
    · obtain rfl : m = next (terms j) := by simpa using new
      refine ⟨j+2,by omega,?_⟩
      simp [a,terms]

/-- If the forced predecessor appears in the sequence, its destination appears as well. -/
theorem hit_of_forcing (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : 1 ≤ n)
    (hx : a n = forcing m) : ∃ j : ℕ, 1 ≤ j ∧ a j = m := by
  by_cases hin : m ∈ terms (n-1)
  · exact mem_hits _ hin
  · have hnext := next_forced _ m hm hx hin
    refine ⟨n+1,by omega,?_⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    subst n
    simpa [a,terms] using hnext

end DecimalRemainders
