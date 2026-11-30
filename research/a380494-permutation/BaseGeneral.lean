import Mathlib

namespace BaseDigitGreedy

def S (b n : ℕ) := (Nat.digits b n).sum
abbrev D (b n : ℕ) := S b n+1

def rep (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 1+b*rep b k

private theorem sum_low {b v : ℕ} (hb : 1 < b) (hv : v < b) (u : ℕ) :
    S b (v+b*u)=v+S b u := by
  by_cases nz : v ≠ 0 ∨ u ≠ 0
  · simp [S,Nat.digits_add b hb v u hv nz]
  · push Not at nz; simp [S,nz.1,nz.2]

private theorem div_sum {b n : ℕ} (hb : 1 < b) : S b n = n%b+S b (n/b) :=
  (congrArg (S b) (Nat.mod_add_div n b).symm).trans (sum_low hb (Nat.mod_lt _ (by omega)) _)

private theorem splitDigits {b k l h : ℕ} (hb : 1 < b) (bound : l < b^k) :
    S b (l + b^k*h) = S b l + S b h := by
  induction k generalizing l h with
  | zero => simp_all [S]
  | succ k ih =>
    have hl : l/b < b^k := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [pow_succ] at bound)
    have re := Nat.mod_add_div l b
    calc S b (l+b^(k+1)*h) = S b (l%b+b*(l/b+b^k*h)) := by congr 1; rw [pow_succ]; nlinarith
         _ = l%b+(S b (l/b)+S b h) := by rw [sum_low hb (Nat.mod_lt _ (by omega)),ih hl]
         _ = S b l + S b h := by rw [div_sum (n:=l) hb]; omega

private theorem complement {b k u v : ℕ} (hb : 1 < b) (eq : u+v+1=b^k) :
    S b u+S b v=(b-1)*k := by
  induction k generalizing u v with
  | zero => simp_all [S]
  | succ k ih =>
    rw [pow_succ] at eq
    have xu := Nat.mod_add_div u b
    have xv := Nat.mod_add_div v b
    have hu := Nat.mod_lt u (show 0<b by omega)
    have hv := Nat.mod_lt v (show 0<b by omega)
    let r := u%b+v%b+1
    have spec : r+b*(u/b+v/b) = b^k*b := by dsimp [r]; nlinarith
    have div : b ∣ r := (Nat.dvd_add_iff_left (dvd_mul_right b (u/b+v/b))).2
      (spec ▸ dvd_mul_left b (b^k))
    have req : r=b := by
      obtain ⟨t,ht⟩ := div
      have hpos : 0 < r := by dsimp [r]; omega
      have hlt : r < b*2 := by dsimp [r]; omega
      rw [ht] at hlt
      have := (Nat.mul_lt_mul_left (show 0 < b by omega)).mp hlt
      interval_cases t <;> simp_all
    have qeq : u/b+v/b+1=b^k := Nat.eq_of_mul_eq_mul_left (show 0 < b by omega) (by nlinarith)
    have hrec := ih qeq
    rw [div_sum (n:=u) hb,div_sum (n:=v) hb]
    dsimp [r] at req
    rw [Nat.mul_succ]
    omega

private theorem bounded_digits {b k n : ℕ} (hb : 1 < b) (hn : n < b^k) :
    S b n ≤ (b-1)*k := by
  have := complement (k:=k) (u:=n) (v:=b^k-n-1) hb (by omega)
  omega

private theorem witness_sum {b k d : ℕ} (hb : 1 < b) (hp : 0 < d) (hd : d ≤ b^k) :
    S b (d*(b^k-1))=(b-1)*k := by
  have hten : 0 < b^k := pow_pos (by omega) _
  have he : d*(b^k-1)=(b^k-d)+b^k*(d-1) := by
    have h1 := Nat.sub_add_cancel hd
    have h2 := Nat.sub_add_cancel (show 1 ≤ d by omega)
    have h3 := Nat.sub_add_cancel (show 1 ≤ b^k by omega)
    nlinarith
  rw [he,splitDigits hb (by omega)]
  exact complement hb (by omega)

private theorem rep_id (b k : ℕ) (hb : 1 < b) : (b-1)*rep b k+1=b^k := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep,pow_succ,←ih]; have := Nat.sub_add_cancel (show 1 ≤ b by omega); nlinarith

private theorem rep_sum (b k : ℕ) (hb : 1 < b) : S b (rep b k)=k := by
  induction k with
  | zero => simp [rep,S]
  | succ k ih => rw [rep,sum_low hb hb,ih]; omega

private theorem rep_large {b : ℕ} (hb : 1 < b) (k : ℕ) : k ≤ rep b k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [rep]; nlinarith

private theorem exp_bound {b k : ℕ} (hb : 1 < b) (hk : 3 ≤ k) : 2*((b-1)*k)+1 < b^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show 2 ≤ b by omega)
    rw [hc]
    have hsub : 2+c-1=c+1 := by omega
    rw [hsub]
    nlinarith [Nat.zero_le (c^3), Nat.zero_le (c^2)]
  | succ k hk ih =>
    rw [pow_succ,Nat.mul_succ]
    have h := Nat.mul_le_mul_left (b^k) hb
    have h' := Nat.mul_le_mul_left (b-1) (show 1 ≤ k by omega)
    nlinarith

def Greedy (b : ℕ) (a : ℕ → ℕ) := a 0=1 ∧ ∀ n,
  IsLeast {m : ℕ | 0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ D b (a n) ∣ m} (a (n+1))

private theorem positive {b : ℕ} {a : ℕ → ℕ} (w : Greedy b a) (n : ℕ) : 0 < a n := by
  cases n with
  | zero => rw [w.1]; decide
  | succ n => exact (w.2 n).1.1

private theorem injective {b : ℕ} {a : ℕ → ℕ} (w : Greedy b a) : Function.Injective a := by
  have before (i j : ℕ) (h : i<j) : a i ≠ a j := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    exact (w.2 n).1.2.1 i (by omega)
  exact fun i j he => le_antisymm (le_of_not_gt (fun h => before j i h he.symm))
    (le_of_not_gt (fun h => before i j h he))

private theorem hit_trigger {b d i : ℕ} {a : ℕ → ℕ} (w : Greedy b a)
    (he : D b (a i)=d) (absent : ∀ j, a j ≠ d) : False := by
  have up := (w.2 i).2 (show 0 < d ∧ (∀ j ≤ i,a j ≠ d) ∧ D b (a i) ∣ d from
    ⟨by rw [←he]; exact Nat.succ_pos _,fun j _ => absent j,he ▸ dvd_refl _⟩)
  exact absent (i+1) (le_antisymm up (Nat.le_of_dvd (positive w _) (he ▸ (w.2 i).1.2.2)))

private theorem powers_occur {b : ℕ} {a : ℕ → ℕ} (hb : 1 < b) (w : Greedy b a) (t : ℕ)
    (ht : 3 ≤ t) : ∃ i, a i=b^t := by
  by_contra! absent
  let k := rep b t
  have value : (b-1)*k+1=b^t := rep_id _ _ hb
  have kbig : 3 ≤ k := ht.trans (rep_large hb t)
  have scale := exp_bound hb kbig
  have forbidden {i : ℕ} (eq : S b (a i)=(b-1)*k) : False :=
    hit_trigger w (i:=i) (d:=b^t) ((congrArg (·+1) eq).trans value) absent
  have limited {i : ℕ} (bound : D b (a i) ≤ 2*((b-1)*k)+1) : a (i+1) < b^(2*k) := by
    let d := D b (a i)
    have dp : 0<d := Nat.succ_pos _
    have lt : d<b^k := bound.trans_lt scale
    have ten : 1 < b^k := by omega
    let v := d*(b^k-1)
    have sumv : S b v = (b-1)*k := witness_sum hb dp lt.le
    have up := (w.2 i).2 (show 0 < v ∧ (∀ j ≤ i, a j ≠ v) ∧ D b (a i) ∣ v from
      ⟨Nat.mul_pos dp (by omega),fun j _ he => forbidden (he ▸ sumv),dvd_mul_right _ _⟩)
    have vl : v < b^k*b^k := Nat.mul_lt_mul_of_lt_of_lt lt (by omega)
    rw [two_mul,pow_add]; exact up.trans_lt vl
  have bound (i : ℕ) : D b (a i) ≤ 2*((b-1)*k)+1 := by
    induction i with
    | zero =>
      have so : S b 1=1 := by simpa [rep] using rep_sum b 1 hb
      rw [w.1]; dsimp [D]; rw [so]
      have hb1 : 0<b-1 := by omega
      have hk1 : 0<k := by omega
      have := Nat.mul_pos hb1 hk1
      omega
    | succ i ih =>
      have lim := bounded_digits hb (limited ih)
      dsimp [D]; rw [show (b-1)*(2*k)=2*((b-1)*k) by ring] at lim
      omega
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 (injective w).nat_tendsto_atTop) (b^(2*k)))
  exact (limited (bound N)).not_ge (hN (N+1) (by omega))

private theorem timesOfLarge {a : ℕ → ℕ} {b r : ℕ} (hb : 1 < b) (hr : 0<r)
    (all : ∀ t, 3 ≤ t → ∃ j, a j=b^t*r) (N : ℕ) : ∃ j ≥ N, D b (a j)=S b r+1 := by
  let M := (Finset.range (N+1)).sup a
  let t := M+3
  obtain ⟨j,hj⟩ := all t (by dsimp [t]; omega)
  have shift : S b (b^t*r)=S b r := by simp [S,Nat.digits_base_pow_mul hb hr]
  refine ⟨j,?_,by rw [hj]; exact congrArg (·+1) shift⟩
  by_contra! h
  have le : a j ≤ M := Finset.le_sup (f:=a) (Finset.mem_range.mpr (by omega))
  have p : t < b^t := Nat.lt_pow_self hb
  have := Nat.le_mul_of_pos_right (b^t) hr
  have less : M<t := by dsimp [t]; omega
  omega

private theorem occurs_of_frequent {b d m : ℕ} {a : ℕ → ℕ} (w : Greedy b a) (hm : 0 < m) (hd : d ∣ m)
    (hits : ∀ N, ∃ j ≥ N, D b (a j)=d) : ∃ i, a i=m := by
  by_contra! missing
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 (injective w).nat_tendsto_atTop) (m+1))
  obtain ⟨j,hj,he⟩ := hits N
  have up := (w.2 j).2 (show 0 < m ∧ (∀ i ≤ j,a i ≠ m) ∧ D b (a j) ∣ m from
    ⟨hm,fun i _ => missing i,he ▸ hd⟩)
  have := hN (j+1) (by omega)
  omega

private theorem parity (b k : ℕ) (hb : b % 2 = 1) : rep b k ≡ k [MOD 2] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (1+b*rep b k)%2=(k+1)%2
    rw [Nat.add_mod,Nat.mul_mod,hb,one_mul]
    change rep b k % 2 = k % 2 at ih
    omega

/-- For any integer base at least two, the rule permutes the positive integers. -/
theorem permutation {b : ℕ} {a : ℕ → ℕ} (hb : 1 < b) (w : Greedy b a) :
    Set.BijOn a Set.univ (Set.Ioi 0) := by
  have two : ∀ n, 0 < n → 2 ∣ n → ∃ i, a i=n := by
    intro n hn hd
    apply occurs_of_frequent w hn hd
    have so : S b 1=1 := by simpa [rep] using rep_sum b 1 hb
    simpa [so] using timesOfLarge (a:=a) (r:=1) hb (by decide) (by simpa using powers_occur hb w)
  have base : ∀ n, 0 < n → b ∣ n → ∃ i, a i=n := by
    intro n hn hd
    apply occurs_of_frequent w hn hd
    let R := rep b (b-1)
    have rp : 0<R := lt_of_lt_of_le (by omega : 0<b-1) (rep_large hb _)
    have mult (t : ℕ) (ht : 3 ≤ t) : 2 ∣ b^t*R := by
      by_cases even : 2 ∣ b
      · obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
        rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right even _) _
      have bo : b%2=1 := by omega
      have re := parity b (b-1) bo
      change R%2=(b-1)%2 at re
      exact dvd_mul_of_dvd_right (by omega : 2 ∣ R) _
    have eq : S b R + 1 = b := by dsimp [R]; rw [rep_sum _ _ hb]; omega
    simpa [eq] using timesOfLarge (a:=a) hb rp (fun t ht=>two _ (Nat.mul_pos (pow_pos (by omega) _) rp) (mult t ht))
  refine ⟨fun n _ => positive w n,(injective w).injOn,?_⟩
  intro m hm
  have hmp : 0 < m := hm
  by_cases h : m=1
  · exact ⟨0,Set.mem_univ _,w.1.trans h.symm⟩
  have rp : 0 < rep b (m-1) := lt_of_lt_of_le (by omega : 0 < m-1) (rep_large hb _)
  have hits := timesOfLarge (a:=a) hb rp (fun t ht => base _ (Nat.mul_pos (pow_pos (by omega) _) rp) (by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
    rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  obtain ⟨i,hi⟩ := occurs_of_frequent w hmp (dvd_refl m) (fun N => by
    obtain ⟨j,hj,he⟩ := hits N
    exact ⟨j,hj,by rw [he,rep_sum _ _ hb]; omega⟩)
  exact ⟨i,Set.mem_univ _,hi⟩

#print axioms permutation
end BaseDigitGreedy
