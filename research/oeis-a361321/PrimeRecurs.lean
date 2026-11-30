import OMAStatements.S_oeis_a361321

/-!
# Prime recurrence in OEIS A361321

All greedy choices exist, every positive-index term is a nonprime squarefree
integer, and each prime divides terms at arbitrarily large indices.
-/

namespace OMA.A361321

open OMA.S_oeis_a361321
open Filter

/-- Zero-based indexing of the positive-index sequence. -/
noncomputable abbrev B (k : ℕ) := a (k + 1)

private theorem buildExt (k : ℕ) : ∃ x, build (k + 1) = x :: build k := by
  suffices H : ∀ j, (∃ x, build (j + 1) = x :: build j) ∧
      (∃ y, build (j + 2) = y :: build (j + 1)) from (H k).1
  intro j
  induction j with
  | zero => exact ⟨⟨1, rfl⟩, ⟨6, rfl⟩⟩
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨x, hx⟩ := ih.1
    obtain ⟨y, hy⟩ := ih.2
    change ∃ z, build (j+3) = z :: build (j+2)
    rw [build, hy, hx]
    exact ⟨_, rfl⟩

theorem listStep (k : ℕ) : build (k+1) = B k :: build k := by
  obtain ⟨x,hx⟩ := buildExt k
  simp only [B, a, hx, List.headD_cons]

theorem memBuild (k m : ℕ) : m ∈ build k ↔ ∃ i < k, B i = m := by
  induction k with
  | zero => simp [build]
  | succ k ih =>
    rw [listStep, List.mem_cons, ih]
    constructor
    · rintro (h|⟨i,hi,he⟩)
      · exact ⟨k, by omega, h.symm⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i,hi,he⟩
      by_cases hi' : i=k
      · subst i; exact Or.inl he.symm
      · exact Or.inr ⟨i, by omega, he⟩

def Eligible (k m : ℕ) : Prop :=
  P m ∧ m ∉ build (k+2) ∧ 1 < Nat.gcd m (B (k+1)) ∧
    Nat.gcd m (B k) = 1 ∧ ¬ m ∣ B (k+1)

theorem greedyEq (k : ℕ) : B (k+2) = sInf {m | Eligible k m} := by
  have h : build (k+2) = B (k+1) :: B k :: build k :=
    (listStep (k+1)).trans (by rw [← listStep k])
  change (build (k+3)).headD 0 = _
  rw [build, h]
  simp only [List.headD_cons]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, Eligible, h]

theorem greedyLe {k m : ℕ} (h : Eligible k m) : B (k+2) ≤ m := by
  rw [greedyEq]; exact Nat.sInf_le h

theorem sqDvd {b c : ℕ} (hb : Squarefree b) (hc : c ≠ 0)
    (h : ∀ r, r.Prime → r ∣ b → r ∣ c) : b ∣ c := by
  rw [← Nat.prod_primeFactors_of_squarefree hb]
  apply (Nat.prod_primeFactors_dvd_iff hc).2
  intro r hr
  obtain ⟨hpr,hrb,_⟩ := Nat.mem_primeFactors.mp hr
  exact Nat.mem_primeFactors.mpr ⟨hpr,h _ hpr hrb,hc⟩

/-- A single upper bound on all terms in a finite prefix. -/
noncomputable def prefixBound (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, B i

theorem lePrefix {i k : ℕ} (hi : i < k) : B i ≤ prefixBound k :=
  Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)

theorem largeUnused {k m : ℕ} (hm : prefixBound k < m) : m ∉ build k := by
  intro h
  obtain ⟨i,hi,rfl⟩ := (memBuild _ _).mp h
  have := lePrefix hi
  omega

theorem pairP {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hne : r ≠ q) : P (r*q) :=
  ⟨(Nat.squarefree_mul ((Nat.coprime_primes hr hq).2 hne)).2 ⟨hr.squarefree,hq.squarefree⟩,
    Nat.not_prime_mul hr.ne_one hq.ne_one⟩

theorem gcdGt {r m b : ℕ} (hr : r.Prime) (hm : r ∣ m) (hb : r ∣ b) (hpos : 0 < b) :
    1 < Nat.gcd m b :=
  lt_of_lt_of_le hr.one_lt <| Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hpos) (Nat.dvd_gcd hm hb)

theorem eligiblePair {k r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hne : r ≠ q)
    (hrb : r ∣ B (k+1)) (hrc : ¬r ∣ B k) (hqb : ¬q ∣ B (k+1))
    (hqc : ¬q ∣ B k) (hu : r*q ∉ build (k+2)) (hpos : 0 < B (k+1)) :
    Eligible k (r*q) :=
  ⟨pairP hr hq hne, hu, gcdGt hr (dvd_mul_right _ _) hrb hpos,
    (hr.coprime_iff_not_dvd.mpr hrc |>.mul_left (hq.coprime_iff_not_dvd.mpr hqc)),
    fun h => hqb (dvd_trans (dvd_mul_left _ _) h)⟩

private theorem existsEligible {k : ℕ} (hb : P (B (k+1))) (hc : P (B k))
    (hbc : ¬ B (k+1) ∣ B k) : ∃ m, Eligible k m := by
  obtain ⟨r,hr,hrb,hrc⟩ : ∃ r, r.Prime ∧ r ∣ B (k+1) ∧ ¬r ∣ B k := by
    by_contra! h
    exact hbc (sqDvd hb.1 hc.1.ne_zero h)
  obtain ⟨q,hq0,hq⟩ := Nat.exists_infinite_primes (prefixBound (k+2)+1)
  have hbl := lePrefix (i:=k+1) (k:=k+2) (by omega)
  have hcl := lePrefix (i:=k) (k:=k+2) (by omega)
  have hrle := Nat.le_of_dvd hb.1.ne_zero.bot_lt hrb
  have hqle : q ≤ r*q := Nat.le_mul_of_pos_left q hr.pos
  exact ⟨r*q, eligiblePair hr hq (by omega) hrb hrc
    (fun h => by have := Nat.le_of_dvd hb.1.ne_zero.bot_lt h; omega)
    (fun h => by have := Nat.le_of_dvd hc.1.ne_zero.bot_lt h; omega)
    (largeUnused (by omega)) hb.1.ne_zero.bot_lt⟩

private theorem invariants (k : ℕ) :
    P (B k) ∧ P (B (k+1)) ∧ ¬ B (k+1) ∣ B k := by
  induction k with
  | zero =>
    change P 1 ∧ P 6 ∧ ¬6 ∣ 1
    exact ⟨⟨squarefree_one, by decide⟩, pairP (r:=2) (q:=3) (by decide) (by decide) (by decide), by decide⟩
  | succ k ih =>
    have h := existsEligible ih.2.1 ih.1 ih.2.2
    have hm : Eligible k (B (k+2)) := by rw [greedyEq]; exact Nat.sInf_mem h
    exact ⟨ih.2.1,hm.1,hm.2.2.2.2⟩

theorem termP (k : ℕ) : P (B k) := (invariants k).1

theorem step (k : ℕ) : Eligible k (B (k+2)) := by
  obtain ⟨hc,hb,hbc⟩ := invariants k
  rw [greedyEq]; exact Nat.sInf_mem (existsEligible hb hc hbc)

theorem termInj : Function.Injective B := by
  suffices h : ∀ i j, i < j → B i ≠ B j by
    intro i j he
    rcases lt_trichotomy i j with hlt|hEq|hgt
    · exact (h _ _ hlt he).elim
    · exact hEq
    · exact (h _ _ hgt he.symm).elim
  intro i j hij he
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      have : i=0 := by omega
      subst i
      change 1 = 6 at he
      omega
    | succ j =>
      exact (step j).2.1 ((memBuild _ _).2 ⟨i,hij,he⟩)

/-- All positive-index terms are nonprime and squarefree. -/
theorem mapsTo : Set.MapsTo a (Set.Ici 1) {m | P m} := by
  intro n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by change 1 ≤ n at hn; omega)
  exact termP i

/-- No term is used twice at positive indices. -/
theorem injOn : Set.InjOn a (Set.Ici 1) := by
  intro x hx y hy h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by change 1 ≤ x at hx; omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by change 1 ≤ y at hy; omega)
  exact congrArg Nat.succ (termInj (show B i = B j from h))


theorem termPos (i : ℕ) : 0 < B i := (termP i).1.ne_zero.bot_lt

theorem primeNotCommon {q x y : ℕ} (hq : q.Prime) (hx : q ∣ x)
    (hxy : Nat.gcd x y = 1) : ¬ q ∣ y := by
  intro hy
  exact hq.not_dvd_one (hxy ▸ Nat.dvd_gcd hx hy)

theorem freshComposite {q m k : ℕ} (hd : q ∣ m) (hf : ∀ i < k, ¬q ∣ B i) :
    m ∉ build k := by
  intro hu
  obtain ⟨i,hi,h⟩ := (memBuild _ _).1 hu
  exact hf i hi (h ▸ hd)

/-- The squarefree terms cannot have all their prime factors bounded by M,
since each such term would divide M!. -/
theorem bigDivisor (M : ℕ) : ∃ q, q.Prime ∧ M < q ∧ ∃ j, q ∣ B j := by
  obtain ⟨j,hj⟩ := (Filter.eventually_atTop.1
    ((Filter.tendsto_atTop.1 termInj.nat_tendsto_atTop) (M.factorial+1)))
  have hbig := hj j (le_refl j)
  by_contra! h
  have hm : B j ∣ M.factorial := sqDvd (termP j).1 (Nat.factorial_ne_zero _) (by
    intro r hr hd
    apply Nat.dvd_factorial hr.pos
    by_contra! hh
    exact h r hr hh j hd)
  have := Nat.le_of_dvd (Nat.factorial_pos _) hm
  omega

theorem newPrime (M K : ℕ) : ∃ k q, K ≤ k ∧ M < q ∧ q.Prime ∧
    q ∣ B (k+2) ∧ ∀ i < k+2, ¬q ∣ B i := by
  classical
  obtain ⟨q,hq,hM,H⟩ := bigDivisor (max M (prefixBound (K+2)))
  let j := Nat.find H
  have hj : q ∣ B j := Nat.find_spec H
  have hn : ∀ i<j, ¬q ∣ B i := fun i hi => Nat.find_min H hi
  have hK : K+2 ≤ j := by
    by_contra! h
    have := lePrefix h
    have := Nat.le_of_dvd (termPos j) hj
    omega
  refine ⟨j-2,q,by omega,by omega,hq,?_,?_⟩ <;> simpa only [show j-2+2=j by omega]

theorem commonPrime (k : ℕ) : ∃ r, r.Prime ∧ r ∣ B (k+2) ∧ r ∣ B (k+1) := by
  have hg := (step k).2.2.1
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (n:= Nat.gcd (B (k+2)) (B (k+1))) (by omega)
  exact ⟨r,hr,dvd_trans hd (Nat.gcd_dvd_left ..),dvd_trans hd (Nat.gcd_dvd_right ..)⟩

/-- At its first appearance, q is paired with a prime factor of the immediately
preceding term. The product of these primes is itself eligible. -/
theorem firstShape {k q : ℕ} (hq : q.Prime) (hqA : q ∣ B (k+2))
    (hf : ∀ i < k+2, ¬q ∣ B i) :
    ∃ r, r.Prime ∧ r ∣ B (k+1) ∧ ¬r ∣ B k ∧ B (k+2) = r*q := by
  obtain ⟨r,hr,hrA,hrb⟩ := commonPrime k
  have hqb := hf (k+1) (by omega)
  have hqc := hf k (by omega)
  have hrc := primeNotCommon hr hrA (step k).2.2.2.1
  have hne : r ≠ q := fun h => hqb (h ▸ hrb)
  have hdiv := ((Nat.coprime_primes hr hq).2 hne).mul_dvd_of_dvd_of_dvd hrA hqA
  have hmin := greedyLe (eligiblePair hr hq hne hrb hrc hqb hqc
    (freshComposite (dvd_mul_left q r) hf) (termPos _))
  exact ⟨r,hr,hrb,hrc,le_antisymm hmin (Nat.le_of_dvd (termPos _) hdiv)⟩


theorem boundedPast {N p m : ℕ} (ha : ∀ i ≥ N, ¬p ∣ B i) (hd : p ∣ m)
    {k : ℕ} (hu : m ∈ build k) : m ≤ prefixBound N := by
  obtain ⟨i,hi,he⟩ := (memBuild _ _).1 hu
  have hin : i < N := by
    by_contra! h
    exact ha i h (he ▸ hd)
  exact he ▸ lePrefix hin

/-- If p disappeared, the smaller alternative r*p must already have occurred,
so r is bounded by the prefix before p disappeared. -/
theorem boundR {N k p q r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpq : p < q)
    (hN : N ≤ k) (ha : ∀ i ≥ N, ¬p ∣ B i) (hrb : r ∣ B (k+1))
    (hrc : ¬r ∣ B k) (hA : B (k+2) = r*q) : r ≤ prefixBound N := by
  have hpb := ha (k+1) (by omega)
  have hpc := ha k hN
  have hrp : r ≠ p := fun h => hpb (h ▸ hrb)
  have hu : r*p ∈ build (k+2) := by
    by_contra hn
    have hl := greedyLe (eligiblePair hr hp hrp hrb hrc hpb hpc hn (termPos _))
    rw [hA] at hl
    exact (Nat.mul_lt_mul_of_pos_left hpq hr.pos).not_ge hl
  exact (Nat.le_mul_of_pos_right r hp.pos).trans (boundedPast ha (dvd_mul_left p r) hu)

/-- The term after r*q must share q with it, and comparison with q*p bounds
the cofactor. It thus supplies a prime s at most p, different from r and p. -/
theorem following {N k p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hN : N ≤ k) (ha : ∀ i ≥ N, ¬p ∣ B i) (hrb : r ∣ B (k+1))
    (hA : B (k+2) = r*q) (hf : ∀ i < k+2, ¬q ∣ B i) :
    ∃ s, s.Prime ∧ s ≤ p ∧ s ∣ B (k+3) ∧ s ≠ r ∧ s ≠ p := by
  have hpb := ha (k+1) (by omega)
  have hpA := ha (k+2) (by omega)
  have hpD := ha (k+3) (by omega)
  have hqb := hf (k+1) (by omega)
  have hqA : q ∣ B (k+2) := hA ▸ dvd_mul_left q r
  have hDb := (step (k+1)).2.2.2.1
  obtain ⟨v,hv,hvD,hvA⟩ := commonPrime (k+1)
  rw [hA] at hvA
  have hqD : q ∣ B (k+3) := by
    rcases hv.dvd_mul.mp hvA with hd|hd
    · have hvr := (Nat.prime_dvd_prime_iff_eq hv hr).mp hd
      exact (primeNotCommon hv hvD hDb (hvr ▸ hrb)).elim
    · simpa only [(Nat.prime_dvd_prime_iff_eq hv hq).mp hd] using hvD
  have hu : q*p ∉ build (k+3) := by
    intro hm
    obtain ⟨i,hi,he⟩ := (memBuild _ _).1 hm
    by_cases hi' : i < k+2
    · exact hf i hi' (he ▸ dvd_mul_right q p)
    · have : i=k+2 := by omega
      subst i
      exact hpA (he ▸ dvd_mul_left p q)
  have hD := greedyLe (eligiblePair (k:=k+1) hq hp (by omega) hqA hqb hpA hpb hu (termPos _))
  obtain ⟨t,ht⟩ := hqD
  have htne : t ≠ 1 := by
    intro h
    have he : B (k+3) = q := by simpa only [h, mul_one] using ht
    exact (termP _).2 (he ▸ hq)
  have htpos : 0 < t := by
    by_contra! h
    have he : t=0 := by omega
    have hz : B (k+3) = 0 := by simpa only [he,mul_zero] using ht
    exact (termP _).1.ne_zero hz
  have htle : t ≤ p := by
    change B (k+3) ≤ q*p at hD
    rw [ht] at hD
    exact Nat.le_of_mul_le_mul_left hD hq.pos
  obtain ⟨s,hs,hsd⟩ := Nat.exists_prime_and_dvd htne
  have hsD : s ∣ B (k+3) := ht ▸ dvd_trans hsd (dvd_mul_left t q)
  have hsr : s ≠ r := fun he => primeNotCommon hs hsD hDb (he ▸ hrb)
  have hsp : s ≠ p := fun he => hpD (he ▸ hsD)
  exact ⟨s,hs,(Nat.le_of_dvd htpos hsd).trans htle,hsD,hsr,hsp⟩

/-- A fixed fresh prime L makes s*p*L eligible two steps after r*q. Its
uniform upper bound contradicts escape to infinity of the injective sequence. -/
theorem contradictAbsence {N p : ℕ} (hp : p.Prime) (ha : ∀ i ≥ N, ¬p ∣ B i) : False := by
  obtain ⟨L,hL0,hL⟩ := Nat.exists_infinite_primes (max (prefixBound N) p + 1)
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.1
    ((Filter.tendsto_atTop.1 termInj.nat_tendsto_atTop) (p*p*L+1))
  obtain ⟨k,q,hK,hLq,hq,hqA,hf⟩ := newPrime L (max J N)
  have hpq : p < q := by omega
  have hN : N ≤ k := by omega
  obtain ⟨r,hr,hrb,hrc,hA⟩ := firstShape hq hqA hf
  have hrM := boundR hp hr hpq hN ha hrb hrc hA
  obtain ⟨s,hs,hsp,hsD,hsr,hsnp⟩ := following hp hq hr hpq hN ha hrb hA hf
  have hpr : p ≠ r := fun he => ha (k+1) (by omega) (he ▸ hrb)
  have hLp : p ≠ L := by omega
  have cop {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hn : x ≠ y) :
      Nat.Coprime x y := (Nat.coprime_primes hx hy).2 hn
  have hprodP : P (s*p*L) := by
    refine ⟨(Nat.squarefree_mul ?_).2 ⟨(pairP hs hp hsnp).1,hL.squarefree⟩,
      Nat.not_prime_mul (by have := Nat.mul_le_mul_right p (show 1 ≤ s from hs.pos); simp at this; have := hp.one_lt; omega) hL.ne_one⟩
    exact (cop hs hL (by omega)).mul_left (cop hp hL hLp)
  have hpd : p ∣ s*p*L := dvd_trans (dvd_mul_left p s) (dvd_mul_right (s*p) L)
  have hu : s*p*L ∉ build (k+4) := by
    intro hu
    have := boundedPast ha hpd hu
    have := Nat.le_mul_of_pos_left L (Nat.mul_pos hs.pos hp.pos)
    omega
  have hcop : Nat.Coprime (s*p*L) (B (k+2)) := by
    rw [hA]
    apply Nat.Coprime.mul_right
    · exact ((cop hs hr hsr).mul_left (cop hp hr hpr)).mul_left (cop hL hr (by omega))
    · exact ((cop hs hq (by omega)).mul_left (cop hp hq (by omega))).mul_left (cop hL hq (by omega))
  have he : Eligible (k+2) (s*p*L) :=
    ⟨hprodP,hu,gcdGt hs (dvd_trans (dvd_mul_right s p) (dvd_mul_right (s*p) L)) hsD
      (termPos _),hcop,fun hd => ha (k+3) (by omega) (dvd_trans hpd hd)⟩
  have hval : B (k+4) ≤ s*p*L := greedyLe he
  have hlim := hJ (k+4) (by omega)
  have hupper : s*p*L ≤ p*p*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsp)
  omega

/-- Every prime divides terms at arbitrarily large positive indices. -/
theorem primeRecurs (p : ℕ) (hp : Nat.Prime p) :
    ∀ N : ℕ, ∃ n ≥ N, p ∣ OMA.S_oeis_a361321.a n := by
  intro N
  by_contra! hn
  exact contradictAbsence (N:=N) hp fun i hi => hn (i+1) (by omega)

end OMA.A361321
