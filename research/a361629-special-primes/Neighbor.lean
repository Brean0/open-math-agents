import Mathlib

namespace PrimeBlock

private theorem power_of_two {v : ℕ} (hv : 0 < v)
    (divisors : ∀ p : ℕ, p.Prime → p ∣ v → p = 2) : ∃ e : ℕ, v = 2^e := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hone : v = 1
    · exact ⟨0,by simp [hone]⟩
    obtain ⟨p,hp,hpv⟩ := Nat.exists_prime_and_dvd hone
    have hp2 := divisors p hp hpv
    subst p
    obtain ⟨k,hk⟩ := hpv
    have hkpos : 0 < k := by omega
    obtain ⟨e,he⟩ := ih k (by omega) hkpos (fun p hp hpk => divisors p hp (hpk.trans ⟨2,by omega⟩))
    exact ⟨e+1,by rw [hk,he,pow_succ,Nat.mul_comm]⟩

/-- The ordinary adjacent-coefficient obstruction at a step with trigger 2. -/
theorem special_prime_of_adjacent {r u v : ℕ} (hr : r.Prime) (hu : 1 < u)
    (hbound : u < 2*r) (huodd : ¬ 2 ∣ u) (hv : 0 < v)
    (adj : u+1 = v ∨ v+1 = u)
    (sameOdd : ∀ p : ℕ, p.Prime → p ≠ 2 → (p ∣ r*u ↔ p ∣ r*v)) :
    ∃ e : ℕ, r+1 = 2^e ∨ 2^e+1 = r := by
  have cop : u.Coprime v := by
    rcases adj with h|h
    · subst v
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    · subst u
      exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm
  have exclude (p : ℕ) (hp : p.Prime) (hpu : p ∣ u) (hpv : p ∣ v) : False :=
    ((Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpu,hpv⟩) cop)
  obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
  have hpne : p ≠ 2 := by rintro rfl; exact huodd hpu
  have hpm := (sameOdd p hp hpne).mp (dvd_mul_of_dvd_right hpu r)
  have hpeq : p = r := by
    rcases hp.dvd_mul.mp hpm with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hp hr).mp h
    · exact (exclude p hp hpu h).elim
  subst p
  have hur : u = r := by
    obtain ⟨c,hc⟩ := hpu
    have hcpos : 0 < c := by
      by_contra! h
      have : c = 0 := by omega
      simp [this] at hc
      omega
    have hclt : c < 2 := by
      by_contra! hc2
      have hle := Nat.mul_le_mul_left r hc2
      rw [Nat.mul_comm 2 r] at hbound
      omega
    have : c = 1 := by omega
    simpa [this] using hc
  subst u
  obtain ⟨e,he⟩ := power_of_two hv (by
    intro p hp hpv
    by_contra hp2
    have hpm := (sameOdd p hp hp2).mpr (dvd_mul_of_dvd_right hpv r)
    rcases hp.dvd_mul.mp hpm with h|h <;> exact exclude p hp h hpv)
  exact ⟨e,by omega⟩

#print axioms special_prime_of_adjacent
end PrimeBlock
