import Instance97
import More101
import More103
import More107
import More109
import More113
import More127

namespace DigitMultiple.Certificate.Extended
open OMA.S_oeis_a380494

/-- Among the seven certified target primes, only these four larger-prime
predecessors survive the finite barriers. Each pair is (smaller, larger). -/
theorem four_possible_inversions {i j : ℕ} (one : 1 ≤ i) (earlier : i < j)
    (prime : (a i).Prime) (target : a j ∈ ({97, 101, 103, 107, 109, 113, 127} : Finset ℕ))
    (inverted : a j < a i) :
    (a j, a i) ∈ ({(101,103), (101,109), (103,109), (107,109)} : Finset (ℕ × ℕ)) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  change (x u).Prime at prime
  change x v ∈ _ at target
  change x v < x u at inverted
  change (x v, x u) ∈ _
  have lt : u < v := by omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at target
  rcases target with h|h|h|h|h|h|h
  · have := ninety_seven_before_every_larger_prime h prime (h ▸ inverted)
    omega
  · obtain hq|hq := larger_prime_before_101 h prime (h ▸ inverted) lt <;> simp [h,hq]
  · have hq := larger_prime_before_103 h prime (h ▸ inverted) lt
    simp [h,hq]
  · have hq := larger_prime_before_107 h prime (h ▸ inverted) lt
    simp [h,hq]
  · have := prime_109_before_every_larger_prime h prime (h ▸ inverted)
    omega
  · have := prime_113_before_every_larger_prime h prime (h ▸ inverted)
    omega
  · have := prime_127_before_every_larger_prime h prime (h ▸ inverted)
    omega

#print axioms four_possible_inversions
end DigitMultiple.Certificate.Extended
