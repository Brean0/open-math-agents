import OMAStatements.S_oeis_a384503

/-!
# Prime-factor introductions in OEIS A384503

OEIS entry and conjecture by David James Sycamore. The base project Lean statement
credits Sudharsan Rajendiran. This argument concerns the first occurrence as a divisor.
-/

namespace OMA.S_oeis_a384503

/-- A prime factor is fresh when it divides none of the terms already present. -/
def FreshFactor (l : List ℕ) (p : ℕ) : Prop := ∀ x ∈ l, ¬ p ∣ x

def allowed (j i : ℕ) (t : List ℕ) : Set ℕ :=
  {k | 0 < k ∧ k ∉ j :: i :: t ∧
    ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))}

private lemma next_eq (j i : ℕ) (t : List ℕ) :
    next (j :: i :: t) = sInf (allowed j i t) := by
  simp [next, allowed, List.getD]

private lemma candidate_le {j i k : ℕ} {t : List ℕ} (h : k ∈ allowed j i t) :
    next (j :: i :: t) ≤ k := by
  rw [next_eq]
  exact csInf_le (OrderBot.bddBelow _) h

lemma chosen_mem {j i : ℕ} {t : List ℕ} (h : (allowed j i t).Nonempty) :
    next (j :: i :: t) ∈ allowed j i t := by
  rw [next_eq]
  exact Nat.sInf_mem h

private lemma allowed_prime {j i q : ℕ} {t : List ℕ} (hj : 1 < i.gcd j)
    (hq : q.Prime) (fresh : FreshFactor (j :: i :: t) q) : q ∈ allowed j i t := by
  refine ⟨hq.pos, fun h => fresh q h dvd_rfl, Or.inr ⟨hj, ?_⟩⟩
  exact ((hq.coprime_iff_not_dvd.mpr (fresh j (by simp))).symm)

private lemma allowed_product {j i r q : ℕ} {t : List ℕ} (hi : 1 < i) (hij : i.gcd j = 1)
    (hr : r.Prime) (hri : r ∣ i) (hq : q.Prime) (fresh : FreshFactor (j :: i :: t) q) :
    r*q ∈ allowed j i t := by
  have hdiv : r ∣ i.gcd (r*q) := Nat.dvd_gcd hri (dvd_mul_right r q)
  refine ⟨Nat.mul_pos hr.pos hq.pos, fun h => fresh _ h (dvd_mul_left q r),
    Or.inl ⟨hij, ?_⟩⟩
  exact hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hdiv)

/-- In a greedy step with controller greater than one, a fresh prime factor is the least
unseen prime. The sharing branch appends the product with a distinct prime divisor of
the controller. The coprime-to-last branch appends the fresh prime itself. -/
theorem fresh_factor_step {j i p : ℕ} {t : List ℕ} (hi : 1 < i) (hp : p.Prime)
    (hf : FreshFactor (j :: i :: t) p) (hd : p ∣ next (j :: i :: t)) :
    (∀ q : ℕ, q.Prime → FreshFactor (j :: i :: t) q → p ≤ q) ∧
    (i.gcd j = 1 → ∃ r : ℕ, r.Prime ∧ r ∣ i ∧ r ≠ p ∧ next (j :: i :: t) = r*p) ∧
    (1 < i.gcd j → next (j :: i :: t) = p) := by
  by_cases h : i.gcd j = 1
  · obtain ⟨u, hu, hui⟩ := Nat.exists_prime_and_dvd (show i ≠ 1 by omega)
    have hn := chosen_mem (Set.nonempty_of_mem (allowed_product hi h hu hui hp hf))
    obtain ⟨hpos, _, hbranch⟩ := hn
    have hg : 1 < i.gcd (next (j :: i :: t)) := by
      rcases hbranch with hc | hc
      · exact hc.2
      · omega
    obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd (show i.gcd (next (j :: i :: t)) ≠ 1 by omega)
    have hri := hrg.trans (Nat.gcd_dvd_left _ _)
    have hrn := hrg.trans (Nat.gcd_dvd_right _ _)
    have hrp : r ≠ p := by rintro rfl; exact hf i (by simp) hri
    have hprod := ((Nat.coprime_primes hr hp).mpr hrp).mul_dvd_of_dvd_of_dvd hrn hd
    have he : next (j :: i :: t) = r*p :=
      Nat.le_antisymm (candidate_le (allowed_product hi h hr hri hp hf)) (Nat.le_of_dvd hpos hprod)
    refine ⟨?_, fun _ => ⟨r, hr, hri, hrp, he⟩, fun h' => by omega⟩
    intro q hq hqf
    have hle := candidate_le (allowed_product hi h hr hri hq hqf)
    rw [he] at hle
    exact Nat.le_of_mul_le_mul_left hle hr.pos
  · have hg := Nat.gcd_pos_of_pos_left j (show 0 < i by omega)
    have hij : 1 < i.gcd j := by omega
    have hc := allowed_prime hij hp hf
    have hn := chosen_mem (Set.nonempty_of_mem hc)
    have he := Nat.le_antisymm (candidate_le hc) (Nat.le_of_dvd hn.1 hd)
    refine ⟨?_, fun h' => False.elim (h h'), fun _ => he⟩
    intro q hq hqf
    exact he ▸ candidate_le (allowed_prime hij hq hqf)

/-- At most one prime can occur as a new factor in a greedy step. -/
theorem unique_fresh_factor {j i p q : ℕ} {t : List ℕ} (hi : 1 < i)
    (hp : p.Prime) (hq : q.Prime)
    (fp : FreshFactor (j :: i :: t) p) (fq : FreshFactor (j :: i :: t) q)
    (dp : p ∣ next (j :: i :: t)) (dq : q ∣ next (j :: i :: t)) : p = q := by
  exact le_antisymm ((fresh_factor_step hi hp fp dp).1 q hq fq)
    ((fresh_factor_step hi hq fq dq).1 p hp fp)

/-- Every smaller prime has already divided a preceding term at the time of the debut. -/
theorem smaller_prime_previously_divides {j i p q : ℕ} {t : List ℕ} (hi : 1 < i)
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (fp : FreshFactor (j :: i :: t) p) (dp : p ∣ next (j :: i :: t)) :
    ∃ x ∈ j :: i :: t, q ∣ x := by
  by_contra! hn
  exact (not_le_of_gt hqp) ((fresh_factor_step hi hp fp dp).1 q hq hn)

#print axioms fresh_factor_step
#print axioms unique_fresh_factor
#print axioms smaller_prime_previously_divides

end OMA.S_oeis_a384503
