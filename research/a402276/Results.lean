import Mathlib

namespace PrimeCluster30

/-- An increasing witness can skip intervening primes. This criterion avoids computing
the number of primes below the proposed starting point. -/
theorem of_witness (v : ℕ → ℕ) (big : 113 < v 0)
    (prime : ∀ k, k ≤ 29 → (v k).Prime)
    (gaps : ∀ k, k < 29 → v k < v (k+1) ∧ v (k+1) ≤ v k + 10) :
    ∃ i : ℕ, 113 < Nat.nth Nat.Prime i ∧
      ∀ j : ℕ, j < 29 → Nat.nth Nat.Prime (i+j+1) ≤ Nat.nth Nat.Prime (i+j) + 10 := by
  let i := Nat.count Nat.Prime (v 0)
  have initial : Nat.nth Nat.Prime i = v 0 := Nat.nth_count (prime 0 (by decide))
  have next_le {r z : ℕ} (hp : z.Prime) (hb : Nat.nth Nat.Prime r < z) :
      Nat.nth Nat.Prime (r+1) ≤ z := by
    by_contra! h
    exact hb.not_ge (Nat.le_nth_of_lt_nth_succ h hp)
  have along : ∀ j ≤ 29, Nat.nth Nat.Prime (i+j) ≤ v j := by
    intro j hj
    induction j with
    | zero => simpa using initial.le
    | succ j ih =>
      exact next_le (prime _ hj) ((ih (by omega)).trans_lt (gaps j (by omega)).1)
  refine ⟨i, initial.symm ▸ big, ?_⟩
  intro j hj
  let z := Nat.nth Nat.Prime (i+j)
  have hz : ∃ k : ℕ, z < v k := ⟨j+1, (along j hj.le).trans_lt (gaps j hj).1⟩
  have hfirst : z < v (Nat.find hz) := Nat.find_spec hz
  have hle : Nat.find hz ≤ j+1 := Nat.find_min' hz ((along j hj.le).trans_lt (gaps j hj).1)
  have hzero : v 0 ≤ z := by
    rw [← initial]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_add_right i j)
  cases hm : Nat.find hz with
  | zero =>
    rw [hm] at hfirst
    omega
  | succ k =>
    rw [hm] at hfirst hle
    have hk : k < Nat.find hz := by omega
    have before : v k ≤ z := le_of_not_gt (Nat.find_min hz hk)
    exact (next_le (prime (k+1) (by omega)) hfirst).trans
      ((gaps k (by omega)).2.trans (Nat.add_le_add_right before _))

end PrimeCluster30

namespace PrimeCluster30.Lower

def barrier (last : ℕ) : List ℕ → Option ℕ
  | [] => none
  | h::t => if last+10 < h then some last else barrier h t

def short (s : List ℕ) : Bool :=
  decide (s.length < 30 ∨ 0 ∉ s) ||
    match barrier 0 s with
    | none => false
    | some t => s.all (fun x => decide (x ≤ t ∨ t+10 < x)) &&
        decide ((s.filter (· ≤ t)).length < 30)

def sieve (s : List ℕ) (p r : ℕ) := s.filter (fun n => (r+n)%p != 0)

def exhausted : List ℕ → List ℕ → Bool
  | [],s => short s
  | p::ps,s => short s ||
      if (List.range p).any (fun r => (sieve s p r).length == s.length) then exhausted ps s
      else (List.range p).all (fun r => exhausted ps (sieve s p r))

theorem enough {s : List ℕ} {f : ℕ → ℕ} (hf : StrictMono f) (mem : ∀ j < 30, f j ∈ s) :
    30 ≤ s.length := by
  have h : (Finset.range 30).image f ⊆ s.toFinset := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact List.mem_toFinset.mpr (mem j (Finset.mem_range.mp hj))
  have hc := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range] at hc
  exact hc.trans s.toFinset_card_le

lemma not_short {s : List ℕ} {f : ℕ → ℕ} (hf : StrictMono f) (zero : f 0 = 0)
    (mem : ∀ j < 30, f j ∈ s) (gaps : ∀ j < 29, f (j+1) ≤ f j + 10) :
    short s = false := by
  have sz := enough hf mem
  have z : 0 ∈ s := zero ▸ mem 0 (by decide)
  simp [short, Nat.not_lt.mpr sz, z]
  split
  · rfl
  · rename_i t ht
    by_contra! bad
    simp at bad
    obtain ⟨sep,len⟩ := bad
    have before : ∀ j < 30, f j ≤ t := by
      intro j hj
      induction j with
      | zero => simp [zero]
      | succ j ih =>
        have prev := ih (by omega)
        have near := gaps j (by omega)
        have dich := sep (f (j+1)) (mem (j+1) hj)
        omega
    have hmem : ∀ j < 30, f j ∈ s.filter (· ≤ t) := by
      intro j hj
      exact List.mem_filter.mpr ⟨mem j hj, by simpa using before j hj⟩
    have := enough hf hmem
    omega

theorem sound {f : ℕ → ℕ} (hf : StrictMono f) (zero : f 0 = 0)
    (gaps : ∀ j < 29, f (j+1) ≤ f j + 10) (ps s : List ℕ)
    (mem : ∀ j < 30, f j ∈ s)
    (avoid : ∀ p ∈ ps, ∃ r < p, ∀ j < 30, (r+f j)%p ≠ 0) :
    exhausted ps s = false := by
  induction ps generalizing s with
  | nil => exact not_short hf zero mem gaps
  | cons p ps ih =>
    have no := not_short hf zero mem gaps
    have rest : ∀ q ∈ ps, ∃ r < q, ∀ j < 30, (r+f j)%q ≠ 0 :=
      fun q h => avoid q (by simp [h])
    simp only [exhausted, no, Bool.false_or]
    split_ifs
    · exact ih s mem rest
    · obtain ⟨r,hr,h⟩ := avoid p (by simp)
      apply Bool.eq_false_iff.mpr
      intro all
      have spec := List.all_eq_true.mp all r (List.mem_range.mpr hr)
      have hm : ∀ j < 30, f j ∈ sieve s p r := by
        intro j hj
        exact List.mem_filter.mpr ⟨mem j hj, by simpa using h j hj⟩
      rw [ih _ hm rest] at spec
      contradiction

def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29]

-- The finite obstruction checks all local residue choices, pruning as soon as there are fewer
-- than 30 candidate positions in the component containing the left endpoint.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
lemma certificate : exhausted primes (List.range 138) = true := by decide +kernel

theorem diameter_lower {f : ℕ → ℕ} (hf : StrictMono f) (zero : f 0 = 0)
    (gaps : ∀ j < 29, f (j+1) ≤ f j + 10)
    (avoid : ∀ p ∈ primes, ∃ r < p, ∀ j < 30, (r+f j)%p ≠ 0) : 138 ≤ f 29 := by
  by_contra! small
  have mem : ∀ j < 30, f j ∈ List.range 138 := by
    intro j hj
    exact List.mem_range.mpr ((hf.monotone (show j ≤ 29 by omega)).trans_lt small)
  have h := sound hf zero gaps primes (List.range 138) mem avoid
  rw [certificate] at h
  contradiction

theorem lower_prime_span (v : ℕ → ℕ) (mono : StrictMono v) (big : 29 < v 0)
    (prime : ∀ j < 30, (v j).Prime) (gap : ∀ j < 29, v (j+1) ≤ v j+10) :
    v 0+138 ≤ v 29 := by
  let f := fun j => v j - v 0
  have lb (j : ℕ) : v 0 ≤ v j := mono.monotone (Nat.zero_le _)
  have hf : StrictMono f := by
    intro j k hj
    have a := lb j
    have b := mono hj
    dsimp [f]
    omega
  have hg : ∀ j < 29, f (j+1) ≤ f j+10 := by
    intro j hj
    have := gap j hj
    dsimp [f]
    omega
  have avoid (p : ℕ) (hp : p ∈ primes) : ∃ r < p, ∀ j < 30, (r+f j)%p ≠ 0 := by
    have hp' : 2 ≤ p ∧ p ≤ 29 := by
      simp [primes] at hp
      omega
    refine ⟨v 0 % p, Nat.mod_lt _ (by omega), ?_⟩
    intro j hj
    have add : v 0 + f j = v j := by dsimp [f]; have := lb j; omega
    rw [Nat.mod_add_mod, add]
    intro hz
    have d := (Nat.dvd_prime (prime j hj)).mp (Nat.dvd_of_mod_eq_zero hz)
    have := lb j
    omega
  have last := diameter_lower hf (by simp [f]) hg avoid
  dsimp [f] at last
  omega

def narrow : List ℕ :=
  [0,2,8,12,18,20,30,32,42,44,48,50,54,60,62,
   68,72,74,78,84,90,98,104,110,114,120,128,132,134,138]

lemma narrow_properties : narrow.length = 30 ∧ narrow.head? = some 0 ∧
    narrow.getLast? = some 138 ∧
    narrow.IsChain (fun x y => x < y ∧ y ≤ x+10) := by decide

lemma narrow_admissible (p : ℕ) (hp : p.Prime) :
    (narrow.toFinset.image (fun x => x % p)).card < p := by
  by_cases small : p ≤ 29
  · have h : ∀ r : Fin 30, r.val.Prime →
        (narrow.toFinset.image (fun x => x % r.val)).card < r.val := by decide
    exact h ⟨p, by omega⟩ hp
  · have h := Finset.card_image_le (s:=narrow.toFinset) (f:=fun x => x % p)
    have hc : narrow.toFinset.card = 30 := by decide
    have hn : p ≠ 30 := fun eqn => (by decide : ¬ Nat.Prime 30) (eqn ▸ hp)
    omega

end PrimeCluster30.Lower

#print axioms PrimeCluster30.Lower.lower_prime_span
#print axioms PrimeCluster30.Lower.narrow_admissible


namespace PrimeCluster30

/-- The residue classes available to a prime larger than 11. -/
def allowed (x : ℕ) : Bool :=
  x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0 && x % 11 != 0

def farthest (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => if allowed (x+k+1) then x+k+1 else farthest x k

/-- Any allowed point reachable from a position at most x is bounded by this step. -/
lemma le_farthest {x y k : ℕ} (hy : y ≤ x+k) (ha : allowed y) :
    y ≤ farthest x k := by
  induction k with
  | zero => simpa [farthest] using hy
  | succ k ih =>
    simp only [farthest]
    split_ifs with h
    · omega
    · apply ih
      by_contra! hn
      have eqn : y = x+k+1 := by omega
      exact h (eqn ▸ ha)

def reach (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => farthest (reach x k) 10

lemma period (q r : ℕ) : allowed (q*2310+r) = allowed r := by
  simp [allowed, Nat.add_mod, Nat.mul_mod]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma finite_bound : ∀ r : Fin 2310, allowed r → reach r 29 ≤ r.val + 238 := by
  decide +kernel

theorem diameter_of_allowed (v : ℕ → ℕ) (ok : ∀ j ≤ 29, allowed (v j))
    (inc : ∀ j < 29, v j ≤ v (j+1))
    (gaps : ∀ j < 29, v (j+1) ≤ v j + 10) : v 29 ≤ v 0 + 238 := by
  let q := v 0 / 2310
  let r : Fin 2310 := ⟨v 0 % 2310, Nat.mod_lt _ (by decide)⟩
  have base : v 0 = q*2310+r.val := by
    dsimp [q,r]
    omega
  have lb : ∀ j ≤ 29, q*2310 ≤ v j := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih => exact (ih (by omega)).trans (inc j (by omega))
  have path : ∀ j ≤ 29, v j ≤ q*2310+reach r j := by
    intro j hj
    induction j with
    | zero => simpa [reach] using base.le
    | succ j ih =>
      have old := ih (by omega)
      have near := gaps j (by omega)
      have below := lb (j+1) hj
      have same : v (j+1) = q*2310+(v (j+1)-q*2310) := by omega
      have good := ok (j+1) hj
      rw [same,period] at good
      have hh := le_farthest (x:=reach r j) (k:=10) (y:=v (j+1)-q*2310) (by omega) good
      simp only [reach]
      omega
  have hr := ok 0 (by decide)
  rw [base,period] at hr
  have h := finite_bound r hr
  have endp := path 29 (by decide)
  omega

lemma prime_allowed {p : ℕ} (hp : p.Prime) (h : 11 < p) : allowed p := by
  have ex (d : ℕ) (h2 : 2 ≤ d) (h11 : d ≤ 11) : p % d ≠ 0 := by
    intro hm
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with t | t <;> omega
  have odd : p % 2 = 1 := by
    have := ex 2 (by decide) (by decide)
    omega
  simp [allowed, odd, ex 3 (by decide) (by decide),
    ex 5 (by decide) (by decide), ex 7 (by decide) (by decide), ex 11 (by decide) (by decide)]

theorem diameter_of_primes (v : ℕ → ℕ) (big : 11 < v 0)
    (prime : ∀ j ≤ 29, (v j).Prime)
    (inc : ∀ j < 29, v j ≤ v (j+1))
    (gaps : ∀ j < 29, v (j+1) ≤ v j + 10) : v 29 ≤ v 0 + 238 := by
  apply diameter_of_allowed v _ inc gaps
  intro j hj
  have lo : 11 < v j := by
    induction j with
    | zero => exact big
    | succ j ih => exact (ih (by omega)).trans_le (inc j (by omega))
  exact prime_allowed (prime j hj) lo

def extreme : List ℕ :=
  [0,10,18,28,36,46,52,60,70,78,88,96,106,112,120,
   126,136,142,150,156,166,172,180,190,198,208,210,220,228,238]

/-- Local divisibility tests leave open attainment of the bound. -/
lemma extreme_properties : extreme.length = 30 ∧ extreme.head? = some 0 ∧
    extreme.getLast? = some 238 ∧
    extreme.IsChain (fun x y => x < y ∧ y ≤ x+10) := by decide

lemma extreme_admissible (p : ℕ) (hp : p.Prime) :
    (extreme.toFinset.image (fun x => x % p)).card < p := by
  by_cases small : p ≤ 29
  · have verified : ∀ r : Fin 30, r.val.Prime →
        (extreme.toFinset.image (fun x => x % r.val)).card < r.val := by decide
    exact verified ⟨p, by omega⟩ hp
  · have h := Finset.card_image_le (s:=extreme.toFinset) (f:=fun x => x % p)
    have hc : extreme.toFinset.card = 30 := by decide
    have hn : p ≠ 30 := fun eqn => (by decide : ¬ Nat.Prime 30) (eqn ▸ hp)
    omega

end PrimeCluster30


namespace PrimeCluster30.Spectrum

/-- Locally admissible 30-point patterns at every even diameter 138, 140, …, 238. -/
def rows : Array (List ℕ) := #[
  [0,2,8,12,18,20,30,32,42,44,48,50,54,60,62,68,72,74,78,84,90,98,104,110,114,120,128,132,134,138],
  [0,8,14,18,20,30,32,42,44,48,50,54,60,62,68,72,74,84,92,98,102,104,110,114,120,128,132,134,138,140],
  [0,4,6,10,12,16,24,30,34,42,46,54,60,70,72,76,82,90,94,96,100,102,112,114,124,126,130,132,136,142],
  [0,2,8,12,20,30,32,42,48,50,54,60,62,68,72,78,84,90,92,98,104,110,114,120,128,132,134,138,140,144],
  [0,6,14,20,24,26,36,38,48,50,54,56,60,66,68,74,78,80,90,98,104,108,110,116,120,126,134,138,144,146],
  [0,4,12,18,22,28,34,42,48,54,58,60,64,70,72,78,82,84,88,90,100,102,112,114,120,124,130,132,138,148],
  [0,2,8,18,24,30,32,38,42,44,48,50,60,62,72,74,80,84,90,98,102,104,108,114,120,128,132,134,140,150],
  [0,2,12,14,24,30,32,38,42,44,48,54,62,68,74,80,84,90,98,102,104,108,110,114,122,128,132,140,150,152],
  [0,4,10,12,18,28,30,34,40,42,48,52,54,60,70,72,82,88,94,100,102,108,114,118,124,130,132,142,150,154],
  [0,2,6,12,14,20,24,32,42,44,54,60,62,66,72,74,80,84,90,96,102,104,110,116,122,126,132,140,150,156],
  [0,2,6,12,18,20,26,30,38,42,48,56,60,62,68,72,80,86,90,96,102,108,110,116,122,126,132,140,150,158],
  [0,6,10,16,18,24,34,36,46,48,58,60,64,66,70,76,78,84,88,90,94,100,108,114,120,130,136,144,154,160],
  [0,6,8,12,18,20,26,32,36,42,48,50,56,62,68,78,80,90,96,98,102,108,110,116,122,132,140,150,158,162],
  [0,8,12,14,18,20,24,32,38,42,48,54,60,62,68,74,78,80,84,90,92,102,110,120,122,132,140,150,158,164],
  [0,4,6,10,12,16,24,30,34,40,46,52,60,66,72,76,82,84,90,94,102,112,114,124,126,136,144,154,160,166],
  [0,8,12,14,18,20,24,32,38,42,48,54,60,62,68,74,78,80,84,90,92,102,110,120,122,132,140,150,158,168],
  [0,8,14,20,24,30,32,38,42,48,50,60,62,72,74,80,84,90,92,98,108,114,120,128,134,140,150,158,168,170],
  [0,6,10,12,16,24,30,34,40,46,52,60,66,70,72,76,82,84,94,102,112,114,124,126,136,144,154,160,166,172],
  [0,2,8,14,18,24,30,32,38,42,44,50,60,62,72,80,84,90,92,102,108,114,120,128,132,140,150,158,168,174],
  [0,6,8,14,20,30,36,38,44,50,54,56,66,68,78,80,84,86,90,96,104,110,120,128,138,146,156,164,174,176],
  [0,4,10,12,18,24,28,34,42,48,54,58,60,70,72,82,84,88,90,100,108,114,124,130,138,142,150,160,168,178],
  [0,2,12,14,24,32,38,42,44,48,54,60,62,68,74,80,84,90,98,102,104,114,122,132,140,150,158,168,174,180],
  [0,2,12,14,18,24,32,38,42,44,48,54,60,62,68,72,80,90,98,104,114,122,132,138,144,152,158,168,174,182],
  [0,4,12,18,24,30,34,40,42,48,52,60,70,72,82,90,94,100,102,108,118,124,132,138,144,154,160,168,178,184],
  [0,2,6,14,20,26,32,36,42,44,50,54,62,72,74,84,90,92,102,110,116,126,134,140,146,156,162,170,180,186],
  [0,2,6,8,12,18,20,26,30,36,42,50,56,62,72,78,86,96,102,110,120,128,138,146,156,162,168,176,186,188],
  [0,4,10,18,24,28,36,40,46,48,54,64,66,70,78,88,96,106,108,118,124,130,138,144,154,160,168,178,186,190],
  [0,6,8,12,20,26,32,36,38,42,48,50,60,68,78,80,90,98,108,116,122,132,140,146,152,162,168,176,186,192],
  [0,2,12,14,18,24,32,38,42,44,48,54,62,68,74,84,90,98,104,114,122,132,140,150,158,168,174,180,188,194],
  [0,4,10,12,16,24,30,34,42,46,54,60,70,76,82,90,100,102,112,114,124,132,142,150,156,166,174,184,192,196],
  [0,2,12,14,18,24,32,38,42,44,48,54,62,68,74,84,90,98,104,114,122,132,140,150,158,168,174,180,188,198],
  [0,2,12,14,18,24,32,38,42,48,54,62,68,74,84,90,98,104,114,122,132,140,150,158,168,174,180,188,198,200],
  [0,4,10,12,16,24,30,34,42,46,54,60,70,76,82,90,100,102,112,114,124,132,142,150,156,166,174,184,192,202],
  [0,8,12,18,20,24,32,38,42,50,60,68,78,84,90,98,108,110,120,122,132,140,150,158,164,174,182,192,200,204],
  [0,6,14,18,24,30,38,48,54,60,68,74,84,90,98,108,116,126,128,138,146,156,158,168,174,180,186,194,200,206],
  [0,4,10,18,24,28,30,40,48,54,60,70,72,82,90,94,102,112,118,124,132,142,150,160,168,178,184,192,202,208],
  [0,2,12,14,20,24,32,42,48,54,62,68,74,84,90,98,104,114,122,132,140,150,158,168,174,180,188,198,200,210],
  [0,2,12,14,20,30,38,48,54,62,68,74,84,90,98,108,114,122,132,140,150,158,168,174,180,188,198,200,210,212],
  [0,4,10,18,28,34,42,52,60,70,72,82,84,94,102,108,118,124,132,142,144,154,160,168,174,184,192,202,210,214],
  [0,2,6,14,24,32,42,44,54,62,66,74,80,90,96,104,110,116,126,132,140,146,156,164,174,182,192,200,210,216],
  [0,2,8,18,26,36,42,50,56,62,72,78,86,96,102,110,120,128,138,146,156,162,168,176,186,188,198,200,210,218],
  [0,10,18,28,34,40,48,54,60,70,76,84,94,100,108,118,126,136,144,154,160,166,174,184,186,196,198,208,214,220],
  [0,8,18,26,36,42,50,56,62,72,78,86,96,102,110,120,128,138,146,156,162,168,176,186,188,198,200,210,218,222],
  [0,8,18,20,30,32,42,50,60,68,78,84,92,98,104,114,120,128,138,144,152,162,170,180,188,198,204,210,218,224],
  [0,10,16,24,34,42,46,54,60,70,76,84,94,102,112,114,124,132,142,150,160,166,174,180,186,196,202,210,216,226],
  [0,8,18,20,30,32,42,50,60,68,78,84,92,98,104,114,120,128,138,144,152,162,170,180,188,198,204,210,218,228],
  [0,8,18,24,32,42,50,60,68,74,84,92,98,104,110,120,122,132,140,150,158,164,174,182,192,200,210,218,228,230],
  [0,10,12,22,24,34,42,52,60,70,76,84,94,96,106,112,120,126,136,144,154,162,172,180,186,196,204,214,222,232],
  [0,8,18,26,36,38,48,56,66,74,84,90,98,104,110,120,126,134,144,150,158,168,176,186,194,204,210,216,224,234],
  [0,8,18,26,36,38,48,56,66,74,84,90,98,108,110,120,126,134,144,150,158,168,176,186,194,200,210,218,228,236],
  [0,10,18,28,34,42,52,60,70,78,88,94,102,108,118,124,132,138,144,154,162,172,180,190,192,202,210,220,228,238]
]

def row (i : Fin 51) := rows[i.val]!

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 6000 in
theorem patterns : ∀ i : Fin 51,
    (row i).length = 30 ∧ (row i).head? = some 0 ∧
    (row i).getLast? = some (138 + 2*i.val) ∧
    (row i).IsChain (fun x y => x < y ∧ y ≤ x+10) ∧
    ∀ p : Fin 30, p.val.Prime → ((row i).toFinset.image (· % p.val)).card < p.val := by
  decide +kernel

theorem admissible (i : Fin 51) (p : ℕ) (hp : p.Prime) :
    ((row i).toFinset.image (· % p)).card < p := by
  obtain ⟨hl,-,-,-,hv⟩ := patterns i
  by_cases small : p ≤ 29
  · exact hv ⟨p, by omega⟩ hp
  · have h := (Finset.card_image_le (s:=(row i).toFinset) (f:=fun x => x % p)).trans
        (List.toFinset_card_le _)
    have hn : p ≠ 30 := fun eqn => (by decide : ¬ Nat.Prime 30) (eqn ▸ hp)
    omega

end PrimeCluster30.Spectrum


namespace PrimeCluster30

/-- A finite list of 30 simultaneous prime forms indexed by their offsets from the first.
The upper bound is 238 and the lower bound is 138. The ten small primes encode the
local admissibility conditions; for all larger primes there are fewer than p offsets. -/
def OffsetWitness : Prop := ∃ b : ℕ, 113 < b ∧ ∃ f : ℕ → ℕ,
  f 0 = 0 ∧ StrictMono f ∧ (∀ j < 29, f (j+1) ≤ f j+10) ∧
  138 ≤ f 29 ∧ f 29 ≤ 238 ∧
  (∀ p ∈ Lower.primes, ∃ r < p, ∀ j < 30, (r+f j)%p ≠ 0) ∧
  ∀ j < 30, (b+f j).Prime

theorem offset_iff :
    (∃ i, 113 < Nat.nth Nat.Prime i ∧
       ∀ j < 29, Nat.nth Nat.Prime (i+j+1) ≤ Nat.nth Nat.Prime (i+j)+10)
    ↔ OffsetWitness := by
  constructor
  · rintro ⟨i,hi,gap⟩
    let v := fun j => Nat.nth Nat.Prime (i+j)
    let b := v 0
    let f := fun j => v j - b
    have mono : StrictMono v := fun _ _ hj =>
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_left hj i)
    have lb (j : ℕ) : b ≤ v j := mono.monotone (Nat.zero_le _)
    have shift (j : ℕ) : b+f j = v j := by dsimp [f]; have := lb j; omega
    have hb : 113 < b := by simpa [b,v] using hi
    have prime (j : ℕ) : (v j).Prime := Nat.prime_nth_prime _
    have hg : ∀ j < 29, v (j+1) ≤ v j+10 := by simpa [v,Nat.add_assoc] using gap
    have hs : StrictMono f := by
      intro j k hj
      have := lb j
      have := mono hj
      dsimp [f]
      omega
    have hbound := diameter_of_primes v (by omega)
        (fun j _ => prime j) (fun j _ => (mono (Nat.lt_succ_self j)).le) hg
    have lbound := Lower.lower_prime_span v mono (by omega) (fun j _ => prime j) hg
    refine ⟨b,hb,f,by simp [f,b],hs,?_,?_,?_,?_,?_⟩
    · intro j hj
      have := hg j hj
      dsimp [f]
      omega
    · have := shift 29
      change v 0+138 ≤ v 29 at lbound
      dsimp [b] at *
      omega
    · have := shift 29
      dsimp [b] at *
      omega
    · intro p hp
      have bounds : 2 ≤ p ∧ p ≤ 29 := by simp [Lower.primes] at hp; omega
      refine ⟨b % p,Nat.mod_lt _ (by omega),?_⟩
      intro j _
      rw [Nat.mod_add_mod, shift]
      intro hz
      have := (Nat.dvd_prime (prime j)).mp (Nat.dvd_of_mod_eq_zero hz)
      have := lb j
      omega
    · intro j _
      rw [shift]
      exact prime j
  · rintro ⟨b,hb,f,z,mono,gaps,-,-,-,prime⟩
    apply of_witness (fun j => b+f j) (by simpa [z] using hb)
      (fun j hj => prime j (by omega))
    intro j hj
    have hm : f j < f (j+1) := mono (Nat.lt_succ_self j)
    have := gaps j hj
    omega

end PrimeCluster30

namespace PrimeCluster30
/-- A single translate of any of the 51 explicit representative patterns suffices. -/
theorem translated_pattern (i : Fin 51) (b : ℕ) (hb : 113 < b)
    (hp : ∀ d ∈ Spectrum.row i, (b+d).Prime) :
    ∃ k, 113 < Nat.nth Nat.Prime k ∧
      ∀ j < 29, Nat.nth Nat.Prime (k+j+1) ≤ Nat.nth Nat.Prime (k+j)+10 := by
  let l := Spectrum.row i
  obtain ⟨hl, zero, -, chain, -⟩ := Spectrum.patterns i
  have len : l.length = 30 := hl
  apply of_witness (fun j => b+l[j]!)
  · omega
  · intro j hj
    have hj' : j < l.length := by omega
    rw [getElem!_pos l j hj']
    exact hp _ (List.getElem_mem hj')
  · intro j hj
    have h0 : j < l.length := by omega
    have h1 : j+1 < l.length := by omega
    have h := (List.isChain_iff_getElem.mp chain) j h1
    rw [getElem!_pos l j h0, getElem!_pos l (j+1) h1]
    change l[j] < l[j+1] ∧ l[j+1] ≤ l[j]+10 at h
    omega

end PrimeCluster30

namespace PrimeCluster30

/-- Finite residue obstructions apply to every admissible pattern, whether or not it
has a currently known prime translate. -/
theorem local_diameter {f : ℕ → ℕ} (hf : StrictMono f) (zero : f 0 = 0)
    (gaps : ∀ j < 29, f (j+1) ≤ f j+10)
    (avoid : ∀ p ∈ Lower.primes, ∃ r < p, ∀ j < 30, (r+f j)%p ≠ 0) :
    138 ≤ f 29 ∧ f 29 ≤ 238 ∧ Even (f 29) := by
  obtain ⟨a,ha,h₂⟩ := avoid 2 (by decide)
  obtain ⟨b,hb,h₃⟩ := avoid 3 (by decide)
  obtain ⟨c,hc,h₅⟩ := avoid 5 (by decide)
  obtain ⟨d,hd,h₇⟩ := avoid 7 (by decide)
  obtain ⟨e,he,h₁₁⟩ := avoid 11 (by decide)
  let base := 1155*a+1540*b+1386*c+330*d+210*e
  have good (j : ℕ) (hj : j ≤ 29) : allowed (base+f j) = true := by
    have h2 := h₂ j (by omega)
    have h3 := h₃ j (by omega)
    have h5 := h₅ j (by omega)
    have h7 := h₇ j (by omega)
    have h11 := h₁₁ j (by omega)
    dsimp [allowed,base]
    simp only [Bool.and_eq_true, bne_iff_ne]
    omega
  have upper := diameter_of_allowed (fun j => base+f j) good
    (fun j _ => Nat.add_le_add_left (hf (Nat.lt_succ_self j)).le base)
    (fun j hj => by have := gaps j hj; omega)
  simp only [zero,Nat.add_zero] at upper
  have first := h₂ 0 (by decide)
  have last := h₂ 29 (by decide)
  rw [zero] at first
  refine ⟨Lower.diameter_lower hf zero gaps avoid,by omega,?_⟩
  exact (Nat.even_iff.mpr (by omega))

end PrimeCluster30

#print axioms PrimeCluster30.offset_iff
#print axioms PrimeCluster30.translated_pattern
#print axioms PrimeCluster30.local_diameter
