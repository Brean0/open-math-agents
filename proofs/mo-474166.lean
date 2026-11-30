import OMAStatements.S_mo_474166

-- Problem: https://lefttosolve.com/p/mo-474166
-- Source: Mikhail Kurkov, MathOverflow 474166 (June 2024).
-- Original statement formalization: Sudharsan Rajendiran.
-- Excedance recurrence: Richard Ehrenborg and Einar Steingrímsson, Proposition 2.5.
-- Related binary matrix recurrence: Peter J. Taylor, MathOverflow 470752 (May 2024).
-- Credit: @Brean0


namespace OMA.Mo474166
open OMA.S_mo_474166

/-- A truncated binomial transform starting at entry `offset + 1`. -/
private def triangle (u : ℕ → ℕ) (offset k : ℕ) : ℕ :=
  ∑ q ∈ Finset.range k, k.choose q * u (offset + q + 1)

private theorem triangle_succ (u : ℕ → ℕ) (b k : ℕ) :
    triangle u b (k+1) = triangle u (b+1) k + u (b+k+1) + triangle u b k := by
  have edges :
      (∑ i ∈ Finset.range k, k.choose (i+1) * u (b+(i+1)+1)) + u (b+1) =
        triangle u b k + u (b+k+1) := by
    have e := Finset.sum_range_succ' (fun i => k.choose i * u (b+i+1)) k
    rw [Finset.sum_range_succ] at e
    simpa [triangle] using e.symm
  unfold triangle
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.add_mul, Finset.sum_add_distrib, Nat.choose_zero_right,
    Nat.one_mul, Nat.add_zero]
  simp only [show ∀ i, b + (i+1) + 1 = b+1+i+1 by omega] at *
  unfold triangle at edges
  simp only [Nat.succ_eq_add_one] at *
  omega

private def rowAt (w : ℕ → ℕ) (k : ℕ) : ℕ :=
  w 1 + k * w 2 + ∑ s ∈ Finset.Icc 3 k, w s

private def runRows (u prev : ℕ → ℕ) (t : ℕ) :=
  (List.range t).foldl (fun s n => jStep u s (n+2)) ((fun _ => 0), u, prev)

private theorem runRows_succ (u prev : ℕ → ℕ) (t : ℕ) :
    runRows u prev (t+1) = jStep u (runRows u prev t) (t+2) := by
  simp [runRows, List.range_succ]

private theorem rowAt_succ (w : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k) :
    rowAt w (k+1) = rowAt w k + w 2 + w (k+1) := by
  unfold rowAt
  rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ k+1)]
  rw [Nat.add_mul]
  omega

private theorem rowAt_two (w : ℕ → ℕ) : rowAt w 2 = w 1 + 2 * w 2 := by
  simp [rowAt]

private theorem rowAt_for_step (u : ℕ → ℕ) (st : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)) (j : ℕ)
    (hj : 2 ≤ j)
    (hprev : ∀ k, 2 ≤ k → k < j → rowAt st.2.2 k = triangle u (j-1-k) k) :
    ∀ k, 2 ≤ k → k ≤ j → rowAt (jStep u st j).1 k = triangle u (j-k) k := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hlo hhi
    by_cases hk : k = 1
    · subst k
      simp [rowAt_two, jStep, triangle, Finset.sum_range_succ,
        show j - 2 + 1 = j-1 by omega, 
        show j - 1 + 1 = j by omega]
    · have hk2 : 2 ≤ k := by omega
      have hklt : k < j := by omega
      have ha : (jStep u st j).1 2 = u j := by simp [jStep]
      have hb : (jStep u st j).1 (k+1) = rowAt st.2.2 k := by
        simp [jStep, rowAt, show k ≠ 0 by omega, show k+1 ≠ 2 by omega,
              show 3 ≤ k+1 by omega, hhi, show Finset.Ico 3 (k+1) = Finset.Icc 3 k by ext i; simp]
      rw [rowAt_succ _ _ hk2, ha, hb, ih hk2 (by omega), hprev k hk2 hklt, triangle_succ]
      rw [show j-(k+1)+1=j-k by omega, show j-(k+1)+k+1=j by omega,
          show j-1-k=j-(k+1) by omega]

private theorem updatedEntries (u : ℕ → ℕ) (st : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)) (j : ℕ) :
    (jStep u st j).2.1 = Function.update st.2.1 j (rowAt (jStep u st j).1 j) := rfl

private theorem rows_invariant (u prev : ℕ → ℕ) (t : ℕ) :
    (∀ k, 2 ≤ k → k ≤ t+1 → rowAt (runRows u prev t).2.2 k = triangle u (t+1-k) k) ∧
    (∀ p, p ≤ t → (runRows u prev t).2.1 (p+1) = triangle u 0 (p+1)) := by
  induction t with
  | zero =>
    constructor
    · omega
    · intro p hp
      have : p = 0 := by omega
      subst p
      simp [runRows, triangle]
  | succ t ih =>
    rw [runRows_succ]
    have hn := rowAt_for_step u (runRows u prev t) (t+2) (by omega)
      (fun k hk hk' => by simpa using ih.1 k hk (by omega))
    constructor
    · exact hn
    · intro p hp
      by_cases heq : p = t+1
      · subst p
        rw [updatedEntries, Function.update_self]
        simpa using hn (t+2) (by omega) (by omega)
      · rw [updatedEntries, Function.update_of_ne (by omega : p+1 ≠ t+2)]
        exact ih.2 p (by omega)

theorem innerCorrect (A : ℕ) (u prev : ℕ → ℕ) (hA : 1 ≤ A) :
    let r := (List.range A).foldl (fun s t => jStep u s (t+2)) ((fun _ => 0), u, prev)
    (∀ p ≤ A, r.2.1 (p+1) = ∑ q ∈ Finset.range (p+1), (p+1).choose q * u (q+1)) ∧
    ((∑ s ∈ Finset.Icc 1 (A+1), r.1 s) + A * r.1 2 = r.2.1 (A+1)) := by
  change (∀ p ≤ A, (runRows u prev A).2.1 (p+1) = _) ∧ _
  constructor
  · intro p hp
    simpa [triangle] using (rows_invariant u prev A).2 p hp
  · obtain ⟨t, rfl⟩ : ∃ t, A = t+1 := ⟨A-1, by omega⟩
    change (∑ s ∈ Finset.Icc 1 (t+2), (runRows u prev (t+1)).1 s) +
      (t+1)*(runRows u prev (t+1)).1 2 = (runRows u prev (t+1)).2.1 (t+2)
    rw [runRows_succ]
    rw [updatedEntries, Function.update_self]
    generalize (jStep u (runRows u prev t) (t+2)).1 = w
    unfold rowAt
    have split (b : ℕ) (hb : b ≤ t+2) : ∑ s ∈ Finset.Icc b (t+2), w s = w b + ∑ s ∈ Finset.Icc (b+1) (t+2), w s := by
      rw [← Finset.insert_Icc_succ_left_eq_Icc hb, Finset.sum_insert]
      · rfl
      · change b ∉ Finset.Icc (b+1) (t+2)
        simp
    rw [split 1 (by omega), split 2 (by omega)]
    ring

end OMA.Mo474166


namespace OMA.Mo474166

open OMA.S_mo_474166

private abbrev OuterState := (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)

private def prefixRun (pre tail : List ℕ) : OuterState :=
  (List.range pre.length).foldl (iStep (pre ++ tail)) ((fun _ => 0), (fun _ => 0), (fun _ => 0))

private lemma run_snoc (pre tail : List ℕ) (d : ℕ) :
    prefixRun (pre ++ [d]) tail =
      iStep (pre ++ d :: tail) (prefixRun pre (d :: tail)) pre.length := by
  simp [prefixRun, List.range_succ, List.append_assoc]

private lemma getD_prefix (pre : List ℕ) (d : ℕ) (tail : List ℕ) :
    (pre ++ d :: tail).getD pre.length 0 = d := by
  simp [List.getD_eq_getElem?_getD]

private lemma getD_prefix_next (pre : List ℕ) (d e : ℕ) (tail : List ℕ) :
    (pre ++ d :: e :: tail).getD (pre.length+1) 0 = e := by
  simp [List.getD_eq_getElem?_getD]

private lemma val_split (N : ℕ) (hN : 0 < N) :
    let d := padicValNat 2 N
    let q := N / 2^(d+1)
    N = 2^d * (2*q+1) := by
  let d := padicValNat 2 N
  let t := N / 2^d
  have hdiv : 2^d ∣ N := pow_padicValNat_dvd
  have hNt : 2^d * t = N := Nat.mul_div_cancel' hdiv
  have ht : ¬ 2 ∣ t := by
    rintro ⟨k, hk⟩
    have hbig : 2^(d+1) ∣ N := ⟨k, by rw [← hNt, hk, pow_succ]; ring⟩
    have := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) hN.ne').mp hbig
    change d + 1 ≤ d at this
    omega
  have hodd : t = 2*(t/2)+1 := by omega
  change N = 2^d * (2*(N / 2^(d+1))+1)
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← hodd]
  exact hNt.symm

private abbrev InnerHyp :=
  ∀ (A : ℕ) (u prev : ℕ → ℕ), 1 ≤ A →
    let r := (List.range A).foldl (fun s t => jStep u s (t+2)) ((fun _ => 0), u, prev)
    (∀ p ≤ A, r.2.1 (p+1) = ∑ q ∈ Finset.range (p+1), (p+1).choose q * u (q+1)) ∧
    ((∑ s ∈ Finset.Icc 1 (A+1), r.1 s) + A * r.1 2 = r.2.1 (A+1))

private abbrev OuterRec (a : ℕ → ℕ) :=
  ∀ m k, a (2^m * (2*k+1)) = ∑ j ∈ Finset.range (m+1), (m+1).choose j * a (2^j*k)

private def prefixCorrect (a : ℕ → ℕ) (N d : ℕ) (tail : List ℕ) (s : OuterState) : Prop :=
  (a N = (∑ j ∈ Finset.Icc 1 (d+1), s.1 j) + d*s.1 2) ∧
  ∀ e rest, tail = e :: rest → e ≤ d →
    ∀ p ≤ e, s.2.1 (p+1) = a (2^p * (N / 2^e))

private lemma finishPass (a : ℕ → ℕ) (ha : OuterRec a) (hinner : InnerHyp)
    (N d q : ℕ) (hNq : N = 2^d*(2*q+1)) (hd : 1 ≤ d)
    (pre tail : List ℕ)
    (hu : ∀ p ≤ d, (if pre.length = 0 then (fun _ : ℕ => 1)
              else (prefixRun pre (d :: tail)).2.1) (p+1) = a (2^p*q)) :
    prefixCorrect a N d tail (prefixRun (pre ++ [d]) tail) := by
  let s := prefixRun pre (d :: tail)
  let u : ℕ → ℕ := if pre.length = 0 then fun _ => 1 else s.2.1
  let r := (List.range d).foldl (fun st t => jStep u st (t+2)) ((fun _ => 0), u, s.2.2)
  obtain ⟨hr, hs⟩ := hinner d u s.2.2 hd
  have hval (p : ℕ) (hp : p ≤ d) : r.2.1 (p+1) = a (2^p*(2*q+1)) := by
    rw [hr p hp, ha]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show u (j+1) = a (2^j*q) from hu j (by simp at hj; omega)]
  rw [run_snoc]
  unfold prefixCorrect
  constructor
  · simpa only [iStep, getD_prefix] using (hNq ▸ (hval d le_rfl).symm.trans hs.symm)
  · intro e rest ht he p hp
    subst tail
    have hmore : pre.length + 1 < (pre ++ d :: e :: rest).length := by simp
    simp only [iStep, getD_prefix, getD_prefix_next, hmore, if_true]
    change r.2.1 (p+1+d-e) = a (2^p*(N/2^e))
    have hindex : p+1+d-e = (p+(d-e))+1 := by omega
    rw [hindex, hval (p+(d-e)) (by omega)]
    congr 1
    have hde : d = e+(d-e) := by omega
    have hdivide : N/2^e = 2^(d-e)*(2*q+1) := by
      rw [hNq, show (2:ℕ)^d = 2^e * 2^(d-e) by rw [← pow_add, ← hde], Nat.mul_assoc]
      exact Nat.mul_div_cancel_left _ (by positivity)
    rw [hdivide,pow_add]; ring

private lemma prefix_value (a : ℕ → ℕ) (h0 : a 0 = 1) (ha : OuterRec a) (hinner : InnerHyp)
    (fuel N : ℕ) (hfuel : N ≤ fuel) (hN : 0 < N) (heven : 2 ∣ N) (tail : List ℕ) :
    prefixCorrect a N (padicValNat 2 N) tail (prefixRun (vals fuel N).reverse tail) := by
  induction fuel generalizing N tail with
  | zero => omega
  | succ fuel ih =>
    let d := padicValNat 2 N
    let q := N / 2^(d+1)
    let W := q*2^d
    have hNq : N = 2^d*(2*q+1) := val_split N hN
    have hd : 1 ≤ d := one_le_padicValNat_of_dvd hN.ne' heven
    have hless : W < N := by
      have hpow : 0 < 2^d := by positivity
      dsimp [W]; rw [hNq]; nlinarith
    have hW2 : 2^d ∣ W := by exact ⟨q, Nat.mul_comm ..⟩
    have hvals : (vals (fuel+1) N).reverse = (vals fuel W).reverse ++ [d] := by
      simp [vals, hN.ne', d, W, q]
    rw [hvals]
    apply finishPass a ha hinner N d q hNq hd
    intro p hp
    by_cases hW : W = 0
    · have hq : q = 0 := (Nat.mul_eq_zero.mp hW).resolve_right (by positivity)
      have hvz : ∀ f, vals f 0 = [] := by
        intro f
        cases f <;> simp [vals]
      simp [hW, hvz, hq, h0]
    · have hpos : 0 < W := Nat.pos_of_ne_zero hW
      have hWfuel : W ≤ fuel := by omega
      have hfpos : 0 < fuel := by omega
      have hpre : (vals fuel W).reverse.length ≠ 0 := by
        cases fuel with
        | zero => omega
        | succ fuel => simp [vals, hW]
      rw [if_neg hpre]
      have hWd : d ≤ padicValNat 2 W :=
        (Nat.pow_dvd_iff_le_padicValNat (by decide) hW).mp hW2
      have heW : 2 ∣ W := by
        have hpow : (2:ℕ)^1 ∣ 2^d := pow_dvd_pow 2 hd
        simpa using hpow.trans hW2
      have hprev := (ih W hWfuel hpos heW (d::tail)).2 d tail rfl hWd p hp
      simpa [W, Nat.mul_div_cancel] using hprev

theorem outerCorrect (a : ℕ → ℕ) (h0 : a 0 = 1) (ha : OuterRec a) (hinner : InnerHyp)
    (N : ℕ) (hN : 0 < N) (heven : 2 ∣ N) :
    let v1 := (vals N N).reverse
    let fin := (List.range v1.length).foldl (iStep v1) ((fun _ => 0), (fun _ => 0), (fun _ => 0))
    let A := v1.getD (v1.length-1) 0
    a N = (∑ s ∈ Finset.Icc 1 (A+1), fin.1 s) + A*fin.1 2 := by
  have hlast : (vals N N).reverse.getD ((vals N N).reverse.length-1) 0 = padicValNat 2 N := by
    cases N with
    | zero => omega
    | succ N =>
      simp [vals, List.getD_eq_getElem?_getD]
  have h := (prefix_value a h0 ha hinner N N le_rfl hN heven []).1
  simpa only [hlast, prefixRun, List.append_nil] using h

end OMA.Mo474166

namespace OMA.Mo474166

/-- Discarding a final string of binary ones uses the recurrence at exponent zero. -/
private theorem removeOnes (a : ℕ → ℕ) (oddEntry : ∀ k, a (2*k+1) = a k) (t N : ℕ) :
    a (2^t * (N+1)-1) = a N := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpos : 0 < 2^t * (N+1) := by positivity
    rw [pow_succ, show (2^t * 2) * (N+1) = 2*(2^t*(N+1)) by ring,
        show 2*(2^t*(N+1))-1 = 2*(2^t*(N+1)-1)+1 by omega, oddEntry, ih]

theorem normalizedInput (a : ℕ → ℕ) (oddEntry : ∀ k, a (2*k+1) = a k) (n : ℕ) :
    let N := (n+1) / 2^padicValNat 2 (n+1) - 1
    a n = a N ∧ 2 ∣ N := by
  let t := padicValNat 2 (n+1)
  let q := (n+1)/2^t
  have hd : 2^t ∣ n+1 := pow_padicValNat_dvd
  have hq : q*(2^t) = n+1 := Nat.div_mul_cancel hd
  have hq0 : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by positivity)
  have hodd : ¬ 2 ∣ q := by
    change ¬ 2 ∣ (n+1)/2^t
    rw [Nat.dvd_div_iff_mul_dvd hd, ← pow_succ]
    exact pow_succ_padicValNat_not_dvd (by omega)
  change a n = a (q-1) ∧ 2 ∣ (q-1)
  constructor
  · have h := removeOnes a oddEntry t (q-1)
    rw [show q-1+1 = q by omega, Nat.mul_comm, hq] at h
    simpa using h
  · omega

end OMA.Mo474166

open OMA.Mo474166

theorem OMA.solution : type_of% @OMA.S_mo_474166.main := by
  intro a h0 ha n
  have hodd (k : ℕ) : a (2*k+1) = a k := by simpa using ha 0 k
  let N := (n+1) / 2 ^ padicValNat 2 (n+1) - 1
  obtain ⟨hval, heven⟩ := normalizedInput a hodd n
  rw [hval]
  unfold OMA.S_mo_474166.a1
  change a N = if N = 0 then 1 else _
  split
  next hz => simpa [hz] using h0
  next hn => exact outerCorrect a h0 ha innerCorrect N (Nat.pos_of_ne_zero hn) heven
