import OMAStatements.S_mo_290565

/-!
# Modular squares with long increasing subsequences

Source: https://mathoverflow.net/questions/290565
Credit: @Brean0

For every real K there are arbitrarily large primes p for which the longest
weakly increasing subsequence of squares modulo p is longer than K √p.
The proof packs disjoint intervals at rational centers, then chooses primes
in a residue class that aligns all those centers simultaneously.
-/

/-! ## Packing rational centers -/

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal BigOperators

noncomputable section

namespace ModularSquares

private def grids (n : ℕ) : Set ℝ := range (fun a : ℤ => (a : ℝ) / n)

private lemma paddedApprox (x : ℝ) (N : ℕ) :
    ∃ b ≥ N, ∃ a : ℤ, |x - (a : ℝ) / (b : ℕ)| < 2 / (b : ℝ)^2 ∧ 0 < b := by
  let B := N + 1
  have hB : 0 < B := by dsimp [B]; omega
  obtain ⟨q, hq, hqn⟩ := Real.exists_rat_abs_sub_le_and_den_le x
    (n := B^3) (pow_pos hB _)
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hqcast : (q : ℝ) = (q.num : ℝ) / q.den := by
    exact_mod_cast (Rat.num_div_den q).symm
  push_cast at hq
  by_cases hbig : N ≤ q.den
  · refine ⟨q.den, hbig, q.num, ?_, q.pos⟩
    rw [← hqcast]
    refine hq.trans_lt ?_
    have hn : (q.den : ℝ) ≤ (B : ℝ)^3 := by exact_mod_cast hqn
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn hden.le]
  · have hs : (q.den : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (show q.den ≤ B by dsimp [B]; omega)
    have hscale : N ≤ B*q.den := le_trans (by dsimp [B]; omega : N ≤ B)
      (Nat.le_mul_of_pos_right _ q.pos)
    refine ⟨B*q.den, hscale, (B : ℤ)*q.num, ?_, Nat.mul_pos hB q.pos⟩
    push_cast
    rw [mul_div_mul_left _ _ hBR.ne', ← hqcast]
    refine hq.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ (B:ℝ)^2 * q.den by positivity)]

private lemma small_radii_ae (h : ℝ) (hh : 0 < h) :
    ∀ᵐ x : ℝ, ∃ᶠ n : ℕ in atTop, ∃ a : ℤ,
      |x - (a : ℝ) / n| < h * (2 / (n : ℝ)^2) := by
  let r : ℕ → ℝ := fun n => 2 / (n : ℝ)^2
  have hr : Tendsto r atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hs := blimsup_thickening_mul_ae_eq (volume : Measure ℝ) (fun _ => True) grids hh r hr
  simp only [blimsup_true] at hs
  filter_upwards [hs] with x hx
  have hall : x ∈ limsup (fun n => thickening (r n) (grids n)) atTop := by
    rw [mem_limsup_iff_frequently_mem, frequently_atTop]
    intro N
    obtain ⟨b, hb, a, ha, _⟩ := paddedApprox x N
    exact ⟨b, hb, mem_thickening_iff.mpr ⟨_, ⟨a, rfl⟩, by simpa [Real.dist_eq] using ha⟩⟩
  have hm : x ∈ limsup (fun n => thickening (h*r n) (grids n)) atTop := (eq_iff_iff.mp hx).mpr hall
  refine (mem_limsup_iff_frequently_mem.mp hm).mono ?_
  intro n hn
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := mem_thickening_iff.mp hn
  exact ⟨a, by simpa [Real.dist_eq] using ha⟩


private def ctr (i : ℕ × ℕ) : ℝ := (i.1 : ℝ) / i.2
private def rad (e : ℝ) (i : ℕ × ℕ) : ℝ := e^2 / (i.2 : ℝ)^2
private def candidates (e : ℝ) : Set (ℕ × ℕ) :=
  {i | 8 ≤ i.2 ∧ 1/2 ≤ ctr i ∧ ctr i + rad e i ≤ 3/4}

private lemma rad_small {e : ℝ} (he : 0 < e) (he' : e ≤ 1)
    {i : ℕ × ℕ} (hi : 8 ≤ i.2) : rad e i ≤ 1/64 := by
  have h : (8:ℝ) ≤ i.2 := by exact_mod_cast hi
  unfold rad
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg ((i.2:ℝ)-8), mul_nonneg (sub_nonneg.mpr he') (add_nonneg he.le zero_le_one)]

private lemma cover_ae {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    Icc (9/16:ℝ) (11/16) ≤ᵐ[volume]
      ⋃ i ∈ candidates e, closedBall (ctr i) (rad e i) := by
  filter_upwards [small_radii_ae (e^2/2) (by positivity)] with x hx hxin
  obtain ⟨b, hb, a, ha⟩ := frequently_atTop.mp hx 8
  have hbR : (8:ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0:ℝ) < b := by linarith
  have hr : e^2/(b:ℝ)^2 ≤ 1/64 := rad_small (i := (0,b)) he he' hb
  have ha' : |x-(a:ℝ)/b| < e^2/(b:ℝ)^2 := by
    convert ha using 1
    ring
  obtain ⟨hleft, hright⟩ := abs_lt.mp ha'
  obtain ⟨hxlo, hxhi⟩ := hxin
  have hctr : 0 < (a:ℝ)/b := by linarith
  have ha0 : 0 ≤ a := by exact_mod_cast (le_of_lt ((div_pos_iff_of_pos_right hbpos).mp hctr))
  have haCast : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha0
  let i : ℕ × ℕ := (a.toNat,b)
  have hi : ctr i = (a:ℝ)/b := by simp only [ctr,i,haCast]
  have hir : rad e i = e^2/(b:ℝ)^2 := rfl
  apply mem_iUnion₂.mpr
  refine ⟨i, ⟨hb, ?_, ?_⟩, ?_⟩
  · rw [hi]; linarith
  · rw [hi, hir]; linarith
  · rw [mem_closedBall, Real.dist_eq, hi, hir]; exact ha'.le


private lemma stage {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    ∃ s : Finset (ℕ × ℕ), (∀ i ∈ s, i ∈ candidates e) ∧
      (s : Set (ℕ × ℕ)).PairwiseDisjoint (fun i => closedBall (ctr i) (rad e i)) ∧
      1/16 < ∑ i ∈ s, 8 * rad e i := by
  classical
  obtain ⟨u, hu, hd, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      (candidates e) ctr (rad e) 1 (fun i hi => (rad_small he he' hi.1).trans (by norm_num)) 4 (by norm_num)
  have hset : (⋃ i ∈ candidates e, closedBall (ctr i) (rad e i)) ⊆
      ⋃ i : u, closedBall (ctr i) (4*rad e i) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, hj, hs⟩ := hcov i hi
    exact mem_iUnion.mpr ⟨⟨j,hj⟩, hs hxi⟩
  have hmass := (measure_mono_ae (cover_ae he he')).trans (measure_mono hset)
  have hsum := hmass.trans (measure_iUnion_le (fun i : u => closedBall (ctr i) (4*rad e i)))
  have hfin : ∃ t : Finset u, 1/16 < ∑ i ∈ t, 8 * rad e i := by
    by_contra! h
    have hlim : (∑' i : u, volume (closedBall (ctr i) (4*rad e i))) ≤ ENNReal.ofReal (1/16) := by
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun t => ?_
      simp_rw [Real.volume_closedBall, ← mul_assoc, show (2:ℝ)*4 = 8 by norm_num]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => by unfold rad; positivity)]
      exact ENNReal.ofReal_le_ofReal (h t)
    have hfalse := hsum.trans hlim
    rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hfalse
    norm_num at hfalse
  obtain ⟨t, ht⟩ := hfin
  let s := t.map (Function.Embedding.subtype _)
  have hs : (s:Set (ℕ×ℕ)) ⊆ u := by
    intro i hi
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
    exact hj ▸ j.property
  refine ⟨s, fun i hi => hu (hs hi), hd.subset hs, ?_⟩
  simpa [s] using ht

theorem packing (K : ℝ) :
    ∃ (s : Finset (ℕ × ℕ)) (δ : (ℕ × ℕ) → ℝ),
      (∀ i ∈ s, 0 < i.2 ∧ 0 < δ i ∧ 1/2 ≤ (i.1:ℝ)/i.2 ∧ (i.1:ℝ)/i.2 + δ i ≤ 3/4) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        (i.1:ℝ)/i.2 + δ i < (j.1:ℝ)/j.2 ∨ (j.1:ℝ)/j.2 + δ j < (i.1:ℝ)/i.2) ∧
      K < ∑ i ∈ s, Real.sqrt (δ i)/(2*i.2) := by
  let e : ℝ := 1/(512*(|K|+1))
  have he : 0 < e := by dsimp [e]; positivity
  have he' : e ≤ 1 := by
    dsimp [e]
    rw [div_le_iff₀ (by positivity)]
    linarith [abs_nonneg K]
  obtain ⟨s, hs, hd, hm⟩ := stage he he'
  have hr (i : ℕ × ℕ) (hi : i ∈ s) : 0 < rad e i := by
    have hb : 0 < i.2 := lt_of_lt_of_le (by decide : 0<8) (hs i hi).1
    unfold rad
    positivity
  refine ⟨s, rad e, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨lt_of_lt_of_le (by decide : 0<8) (hs i hi).1, hr i hi, (hs i hi).2⟩
  · intro i hi j hj hij
    have sep {a b : ℕ × ℕ} (ha : a ∈ s) (hb : b ∈ s)
        (hne : a ≠ b) (hab : ctr a ≤ ctr b) : ctr a + rad e a < ctr b := by
      by_contra! h
      have hm : ctr b ∈ closedBall (ctr a) (rad e a) := by
        rw [mem_closedBall, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
        linarith
      exact Set.disjoint_left.mp (hd ha hb hne) hm (mem_closedBall_self (hr b hb).le)
    rcases le_total (ctr i) (ctr j) with h | h
    · exact Or.inl (sep hi hj hij h)
    · exact Or.inr (sep hj hi hij.symm h)
  · have heq : ∑ i ∈ s, 8*rad e i =
          (16*e) * ∑ i ∈ s, Real.sqrt (rad e i)/(2*i.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hb : 0 < i.2 := lt_of_lt_of_le (by decide : 0<8) (hs i hi).1
      unfold rad
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq he.le, Real.sqrt_sq (by positivity)]
      field_simp
      <;> ring
    rw [heq] at hm
    have h2 : 16 * e * K ≤ 1/16 := by
      dsimp [e]
      field_simp
      linarith [le_abs_self K, abs_nonneg K]
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h (show 0 ≤ 16*e by positivity))) (h2.trans_lt hm)

end ModularSquares

end

/-! ## Concatenating modular-square blocks -/

/-!
# Aligned intervals of increasing modular squares

At a center a/b with b² dividing p+1, the inputs in one arithmetic progression
have a common explicit quadratic formula for their least square residues.
Disjoint bands at increasing positive centers order both coordinates, so all
the resulting finite blocks contribute to a single increasing subsequence.
-/

namespace ModularSquares
open OMA.S_mo_290565

def input (p a b j : ℕ) := a*b*((p+1)/b^2) + b*j

def output (p a b j : ℕ) := a^2*((p+1)/b^2) + 2*a*j + (b*j)^2

noncomputable def center (a b : ℕ) : ℝ := (a:ℝ)/b

theorem residue {p a b j : ℕ} (hd : b^2 ∣ p+1) (hy : output p a b j < p) :
    (input p a b j)^2 % p = output p a b j := by
  let d := (p+1)/b^2
  have hd' : b^2*d=p+1 := Nat.mul_div_cancel' hd
  have he : (input p a b j)^2 = p*(a^2*d+2*a*j)+output p a b j := by
    change (a*b*d+b*j)^2 = p*(a^2*d+2*a*j)+(a^2*d+2*a*j+(b*j)^2)
    calc
      _ = (b^2*d)*(a^2*d+2*a*j)+(b*j)^2 := by ring
      _ = _ := by rw [hd']; ring
  rw [he,Nat.add_mod]
  simp [Nat.mod_eq_of_lt hy]

theorem inputStrict (p a : ℕ) {b : ℕ} (hb : 0<b) : StrictMono (input p a b) := by
  intro i j hij
  unfold input
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hb) _

theorem outputStrict (p a : ℕ) {b : ℕ} (hb : 0<b) : StrictMono (output p a b) := by
  intro i j hij
  unfold output
  apply Nat.add_lt_add_of_le_of_lt
  · gcongr
  · apply Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left hij hb)
    decide

theorem normalized {p a b j : ℕ} (hb : 0<b) (hd : b^2 ∣ p+1) :
    (input p a b j : ℝ) = center a b * (p+1) + (b:ℝ)*j ∧
    (output p a b j : ℝ) = (center a b)^2 * (p+1) + 2*center a b*((b:ℝ)*j) +
      ((b:ℝ)*j)^2 := by
  let d := (p+1)/b^2
  have hd' : b^2*d=p+1 := Nat.mul_div_cancel' hd
  have hreal : (b:ℝ)^2*(d:ℝ)=(p:ℝ)+1 := by exact_mod_cast hd'
  have hb0 : (b:ℝ) ≠ 0 := by positivity
  change ((a*b*d+b*j : ℕ):ℝ) = _ ∧ ((a^2*d+2*a*j+(b*j)^2 : ℕ):ℝ) = _
  push_cast
  rw [← hreal]
  unfold center
  constructor <;> field_simp

noncomputable def radius (p b : ℕ) (δ : ℝ) : ℝ := Real.sqrt (δ*((p:ℝ)+1))/(2*b)

noncomputable def length (p b : ℕ) (δ : ℝ) : ℕ := ⌊radius p b δ⌋₊ + 1

theorem radius_le_length (p b : ℕ) (δ : ℝ) : radius p b δ ≤ (length p b δ : ℝ) := by
  unfold length
  push_cast
  exact (Nat.lt_floor_add_one _).le

structure Band (p a b : ℕ) (δ : ℝ) : Prop where
  den : 0 < b
  aligned : b^2 ∣ p+1
  lower : 1/2 ≤ center a b
  upper : center a b + δ ≤ 3/4
  scale : 4 ≤ δ*((p:ℝ)+1)

theorem coordinates {p a b j : ℕ} {δ : ℝ} (h : Band p a b δ) (hj : j<length p b δ) :
    center a b*((p:ℝ)+1) ≤ (input p a b j : ℝ) ∧
    (input p a b j : ℝ) ≤ (center a b+δ)*((p:ℝ)+1) ∧
    (center a b)^2*((p:ℝ)+1) ≤ (output p a b j : ℝ) ∧
    (output p a b j : ℝ) ≤ (center a b+δ)^2*((p:ℝ)+1) := by
  let P : ℝ := p+1
  let u := center a b
  let t := δ*P
  let z := (b:ℝ)*j
  have hP : 0<P := by dsimp [P]; positivity
  have ht : 4≤t := h.scale
  have ht0 : 0≤t := by linarith
  have hδ : 0 ≤ δ := by by_contra! hn; have := mul_neg_of_neg_of_pos hn hP; dsimp [t] at ht; linarith
  have hup : u+δ≤3/4 := h.upper
  have hul : 1/2≤u := h.lower
  have hu : u≤3/4 := by linarith
  have hz0 : 0≤z := by dsimp [z]; positivity
  have hb : (0:ℝ)<b := by exact_mod_cast h.den
  have rad : 0≤radius p b δ := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hjN : j≤⌊radius p b δ⌋₊ := by simpa [length] using hj
  have hjR : (j:ℝ)≤radius p b δ := (by exact_mod_cast hjN : (j:ℝ)≤(⌊radius p b δ⌋₊:ℕ)).trans (Nat.floor_le rad)
  change (j:ℝ) ≤ Real.sqrt t/(2*b) at hjR
  have hjR' := (le_div_iff₀ (show (0:ℝ)<2*b by positivity)).1 hjR
  have hz : 2*z≤Real.sqrt t := by dsimp [z]; nlinarith
  have hrs := Real.sq_sqrt ht0
  have hr := Real.sqrt_nonneg t
  have hr1 : 1≤Real.sqrt t := by nlinarith [sq_nonneg (Real.sqrt t-1)]
  have hrT : Real.sqrt t≤t := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1)]
  have hzt : z≤t := by linarith
  have hzsq : 4*z^2≤t := by nlinarith [sq_le_sq₀ (by linarith : 0≤2*z) hr |>.2 hz]
  have hinc : 2*u*z + z^2 ≤ t := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) hz0]
  have hsq : u^2*P+t ≤ (u+δ)^2*P := by
    have h1 : 0≤2*u-1+δ := by linarith
    have h2 := mul_nonneg (mul_nonneg hδ h1) hP.le
    dsimp [t]
    nlinarith
  obtain ⟨hx,hy⟩ := normalized (p:=p) (a:=a) (j:=j) h.den h.aligned
  change (input p a b j:ℝ)=u*P+z at hx
  change (output p a b j:ℝ)=u^2*P+2*u*z+z^2 at hy
  change u*P ≤ _ ∧ _ ≤ (u+δ)*P ∧ u^2*P ≤ _ ∧ _ ≤ (u+δ)^2*P
  rw [hx,hy]
  have hz' : 0≤u*z := mul_nonneg (by linarith) hz0
  dsimp [t] at hzt
  exact ⟨by linarith,by nlinarith,by nlinarith [sq_nonneg z],by linarith⟩

theorem pointValid {p a b j : ℕ} {δ : ℝ} (hp : 4≤p) (h : Band p a b δ)
    (hj : j<length p b δ) :
    input p a b j < p ∧ (input p a b j)^2 % p = output p a b j := by
  obtain ⟨_,hx,_,hy⟩ := coordinates h hj
  have hP : (0:ℝ)<p+1 := by positivity
  have hδ : 0 ≤ δ := by
    by_contra! hn
    have := mul_neg_of_neg_of_pos hn hP
    linarith [h.scale]
  have hu : 0 ≤ center a b + δ := by linarith [h.lower]
  have hu1 : center a b+δ≤1 := by linarith [h.upper]
  have hs : (center a b+δ)^2 ≤ 3/4 := by
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1),h.upper]
  have hp' : (4:ℝ)≤p := by exact_mod_cast hp
  have hmax : (3/4:ℝ)*((p:ℝ)+1)<p := by linarith
  constructor
  · exact_mod_cast hx.trans_lt ((mul_le_mul_of_nonneg_right h.upper hP.le).trans_lt hmax)
  · apply residue h.aligned
    exact_mod_cast hy.trans_lt ((mul_le_mul_of_nonneg_right hs hP.le).trans_lt hmax)

/-- Two disjoint bands are ordered strictly in both coordinates. -/
theorem separatedPoints {p a b j c d k : ℕ} {δ ε : ℝ}
    (h : Band p a b δ) (h' : Band p c d ε) (hj : j < length p b δ)
    (hk : k < length p d ε) (hgap : center a b + δ < center c d) :
    input p a b j < input p c d k ∧ output p a b j < output p c d k := by
  obtain ⟨_,hxu,_,hyu⟩ := coordinates h hj
  obtain ⟨hxl,_,hyl,_⟩ := coordinates h' hk
  have hP : (0:ℝ)<p+1 := by positivity
  have hδ : 0 ≤ δ := by
    by_contra! hn
    have := mul_neg_of_neg_of_pos hn hP
    linarith [h.scale]
  have hleft : 0≤center a b+δ := by linarith [h.lower]
  have hright : 0≤center c d := by linarith [h'.lower]
  have hsq := (sq_lt_sq₀ hleft hright).2 hgap
  constructor
  · exact_mod_cast hxu.trans_lt ((mul_lt_mul_of_pos_right hgap hP).trans_le hxl)
  · exact_mod_cast hyu.trans_lt ((mul_lt_mul_of_pos_right hsq hP).trans_le hyl)

noncomputable def block (p a b : ℕ) (δ : ℝ) : Finset ℕ :=
  (Finset.range (length p b δ)).image (input p a b)

theorem memBlock {p a b x : ℕ} {δ : ℝ} : x ∈ block p a b δ ↔
    ∃ j < length p b δ, input p a b j = x := by simp [block]

theorem blockCard (p a : ℕ) {b : ℕ} (hb : 0<b) (δ : ℝ) :
    (block p a b δ).card = length p b δ := by
  simp [block, Finset.card_image_of_injective _ (inputStrict p a hb).injective]

theorem alignedLower {ι : Type*} (s : Finset ι) (A B : ι→ℕ) (δ : ι→ℝ) (p : ℕ)
    (hp : 4≤p) (bands : ∀ i∈s, Band p (A i) (B i) (δ i))
    (sep : ∀ i∈s, ∀ j∈s, i≠j →
      center (A i) (B i)+δ i < center (A j) (B j) ∨
      center (A j) (B j)+δ j < center (A i) (B i)) :
    (∑ i∈s, radius p (B i) (δ i)) ≤ (squareLIS p : ℝ) := by
  classical
  let blocks := fun i => block p (A i) (B i) (δ i)
  let U := s.biUnion blocks
  have hdis : (s : Set ι).PairwiseDisjoint blocks := by
    intro i hi k hk hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨j,hj,he⟩ := memBlock.mp hx
    obtain ⟨l,hl,he'⟩ := memBlock.mp hx'
    rcases sep i hi k hk hne with hi'|hk'
    · have hh := (separatedPoints (bands i hi) (bands k hk) hj hl hi').1
      omega
    · have hh := (separatedPoints (bands k hk) (bands i hi) hl hj hk').1
      omega
  have hsub : U ⊆ Finset.range p := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := memBlock.mp hx'
    exact Finset.mem_range.mpr (pointValid hp (bands i hi) hj).1
  have hmono : ∀ x∈U, ∀ y∈U, x<y → x^2%p ≤ y^2%p := by
    intro x hx y hy hxy
    obtain ⟨i,hi,hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨k,hk,hy'⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨j,hj,rfl⟩ := memBlock.mp hx'
    obtain ⟨l,hl,rfl⟩ := memBlock.mp hy'
    rw [(pointValid hp (bands i hi) hj).2,(pointValid hp (bands k hk) hl).2]
    by_cases he : i=k
    · subst k
      have hjl := (inputStrict p (A i) (bands i hi).den).lt_iff_lt.mp hxy
      exact ((outputStrict p (A i) (bands i hi).den) hjl).le
    · rcases sep i hi k hk he with hi'|hk'
      · exact (separatedPoints (bands i hi) (bands k hk) hj hl hi').2.le
      · have hh := (separatedPoints (bands k hk) (bands i hi) hl hj hk').1
        omega
  have hL : U.card ≤ squareLIS p := by
    unfold squareLIS
    exact Finset.le_sup (f:=Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hmono⟩)
  have hc : U.card = ∑ i∈s, length p (B i) (δ i) := by
    rw [show U.card = ∑ i∈s, (blocks i).card from Finset.card_biUnion hdis]
    apply Finset.sum_congr rfl
    intro i hi
    exact blockCard p (A i) (bands i hi).den (δ i)
  calc
    _ ≤ ∑ i∈s, (length p (B i) (δ i) : ℝ) := Finset.sum_le_sum (fun i _ => radius_le_length ..)
    _ = (U.card : ℝ) := by exact_mod_cast hc.symm
    _ ≤ _ := by exact_mod_cast hL

end ModularSquares

/-! ## Choosing aligned primes -/

namespace ModularSquares
open OMA.S_mo_290565 Finset

/-- Dirichlet's theorem supplies primes congruent to −1 modulo a common
multiple of all denominator squares. The prime may also exceed any cutoff. -/
theorem prime_with_alignment {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hb : ∀ i ∈ s, 0 < b i) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ ∀ i ∈ s, b i ^ 2 ∣ p + 1 := by
  let M := s.lcm (fun i => b i ^ 2)
  have hM : M ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hb i hi).ne'
  let _ : NeZero M := ⟨hM⟩
  obtain ⟨p, hN, hp, eq⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (q := M) (a := (-1 : ZMod M)) isUnit_one.neg N
  have hd : M ∣ p + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one, eq, neg_add_cancel]
  exact ⟨p, hN, hp, fun i hi => (Finset.dvd_lcm hi).trans hd⟩

/-- A single prime satisfies the alignment and all finitely many block-size
inequalities. -/
theorem prime_with_wide_blocks {ι : Type*} (s : Finset ι) (b : ι → ℕ) (δ : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) (hδ : ∀ i ∈ s, 0 < δ i) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧
      (∀ i ∈ s, b i ^ 2 ∣ p + 1) ∧ (∀ i ∈ s, 4 ≤ δ i * ((p : ℝ) + 1)) := by
  classical
  choose T hT using fun i => exists_nat_ge (4 / δ i)
  obtain ⟨p, hp, prime, hd⟩ := prime_with_alignment s b hb (max N (s.sup T))
  refine ⟨p, lt_of_le_of_lt (le_max_left ..) hp, prime, hd, ?_⟩
  intro i hi
  have htp : T i ≤ p := (Finset.le_sup (f := T) hi).trans ((le_max_right ..).trans hp.le)
  have hc : (T i : ℝ) ≤ (p : ℝ) := by exact_mod_cast htp
  have quotient : 4 / δ i ≤ (p : ℝ) + 1 := by linarith [hT i]
  simpa only [mul_comm] using (div_le_iff₀ (hδ i hi)).mp quotient

/-- Any coefficient above two on a cofinal set of primes contradicts the
proposed limit. -/
theorem contradict_limit (C : ℝ) (hC : 2 < C)
    (lower : ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ C * Real.sqrt p ≤ squareLIS p) :
    ¬ (type_of% @OMA.S_mo_290565.main) := by
  intro hypothesis
  obtain ⟨N, cutoff⟩ := hypothesis (C - 2) (by linarith)
  obtain ⟨p, large, prime, bound⟩ := lower N
  have pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast prime.pos)
  have far : C ≤ (squareLIS p : ℝ) / Real.sqrt p := (le_div_iff₀ pos).mpr bound
  have close := (abs_lt.mp (cutoff p prime large.le)).2
  linarith

end ModularSquares

/-! ## The lower bound on a prime progression -/

namespace ModularSquares
open OMA.S_mo_290565

/-- The coefficient of any separated packing gives a lower bound at
arbitrarily large primes. -/
theorem lower_of_packing (s : Finset (ℕ × ℕ)) (δ : (ℕ × ℕ) → ℝ)
    (bands : ∀ i ∈ s, 0 < i.2 ∧ 0 < δ i ∧ 1/2 ≤ center i.1 i.2 ∧
      center i.1 i.2 + δ i ≤ 3/4)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      center i.1 i.2 + δ i < center j.1 j.2 ∨ center j.1 j.2 + δ j < center i.1 i.2)
    (N : ℕ) : ∃ p : ℕ, N < p ∧ p.Prime ∧
      (∑ i ∈ s, Real.sqrt (δ i) / (2 * i.2)) * Real.sqrt p ≤ squareLIS p := by
  obtain ⟨p, hp, prime, factors, wide⟩ := prime_with_wide_blocks s Prod.snd δ
    (fun i hi => (bands i hi).1) (fun i hi => (bands i hi).2.1) (max N 4)
  have h4 : 4 ≤ p := (le_max_right N 4).trans hp.le
  have blocks (i) (hi : i ∈ s) : Band p i.1 i.2 (δ i) :=
    ⟨(bands i hi).1, factors i hi, (bands i hi).2.2.1, (bands i hi).2.2.2, wide i hi⟩
  refine ⟨p, (le_max_left ..).trans_lt hp, prime, ?_⟩
  calc
    (∑ i ∈ s, Real.sqrt (δ i) / (2 * i.2)) * Real.sqrt p ≤
        (∑ i ∈ s, Real.sqrt (δ i) / (2 * i.2)) * Real.sqrt ((p : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
        (Finset.sum_nonneg fun _ _ => by positivity)
    _ = ∑ i ∈ s, radius p i.2 (δ i) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [radius, Real.sqrt_mul (bands i hi).2.1.le]
      ring
    _ ≤ squareLIS p := alignedLower s Prod.fst Prod.snd δ p h4 blocks sep

end ModularSquares

/-! ## Unbounded normalized lengths -/

namespace ModularSquares
open OMA.S_mo_290565

/-- The normalized subsequence lengths exceed every fixed bound at arbitrarily
large primes. -/
theorem arbitrarily_large (K : ℝ) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ K * Real.sqrt p < squareLIS p := by
  obtain ⟨s, δ, bands, sep, weight⟩ := packing K
  obtain ⟨p, large, prime, bound⟩ := lower_of_packing s δ bands sep N
  have pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast prime.pos)
  exact ⟨p, large, prime, (mul_lt_mul_of_pos_right weight pos).trans_le bound⟩

end ModularSquares

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290565.main) := by
  apply ModularSquares.contradict_limit 3 (by norm_num)
  intro N
  obtain ⟨p, large, prime, bound⟩ := ModularSquares.arbitrarily_large 3 N
  exact ⟨p, large, prime, bound.le⟩
