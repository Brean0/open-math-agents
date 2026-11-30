import OMAStatements.S_mo_331250

/-!
# Rational thresholds for the asymmetric game

Source: https://mathoverflow.net/questions/331250
Credit: @Brean0

The optimal count on a finite sequence of fair tosses is an attained natural
maximum. The cutoff inversion characterizes exactly when a target number of
winning strings is achievable. To pass to stationary policies, subtract a
small positive cost per toss from a finite family of horizon values. At a
positive maximum, one stake advances this bound by the cost in expectation.
Following the selected stake at every ratio uniformly recovers the bound
within finitely many tosses. Sending the cost to zero gives the asserted
supremum over stationary policies.
-/


/-! ## Finite-horizon optimal counts -/

namespace AsymmetricGame
open OMA.S_mo_331250

noncomputable def score (f : ℝ → ℕ) (K : ℕ) (a x : ℝ) : ℕ :=
  (if a ≤ x then K else f (a-x)) + (if 1 ≤ x then 0 else f (a/(1-x)))

noncomputable def counts : ℕ → ℝ → ℕ
  | 0, _ => 0
  | n+1, a => sSup {j | ∃ x : ℝ, 0 < x ∧ j = score (counts n) (2^n) a x}

theorem scoreBound {f : ℝ → ℕ} {K : ℕ} (h : ∀ a, f a ≤ K) (a x : ℝ) :
    score f K a x ≤ 2*K := by
  unfold score
  split <;> split <;> first | omega | (have := h (a-x); have := h (a/(1-x)); omega)

theorem countSetNonempty (n : ℕ) (a : ℝ) :
    (Set.ofPred fun j => ∃ x : ℝ, 0 < x ∧ j = score (counts n) (2^n) a x).Nonempty :=
  ⟨_,1,zero_lt_one,rfl⟩

theorem countsBound (n : ℕ) (a : ℝ) : counts n a ≤ 2^n := by
  induction n generalizing a with
  | zero => simp [counts]
  | succ n ih =>
    rw [counts, pow_succ']
    apply csSup_le (countSetNonempty n a)
    rintro _ ⟨x,_,rfl⟩
    exact scoreBound ih a x

theorem countAttain (n : ℕ) (a : ℝ) : ∃ x : ℝ, 0 < x ∧
    counts (n+1) a = score (counts n) (2^n) a x := by
  apply Nat.sSup_mem (countSetNonempty n a)
  refine ⟨2*2^n, ?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact scoreBound (countsBound n) a x

theorem scoreLe (n : ℕ) (a x : ℝ) (hx : 0 < x) :
    score (counts n) (2^n) a x ≤ counts (n+1) a := by
  apply le_csSup ?_ (show score (counts n) (2^n) a x ∈
    {j | ∃ z : ℝ, 0 < z ∧ j = score (counts n) (2^n) a z} from ⟨x,hx,rfl⟩)
  refine ⟨2*2^n, ?_⟩
  rintro _ ⟨z,_,rfl⟩
  exact scoreBound (countsBound n) a z

noncomputable def opt (n : ℕ) (a : ℝ) : ℝ := counts n a / (2:ℝ)^n

noncomputable def pay (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ((if a ≤ x then 1 else f (a-x)) + (if 1 ≤ x then 0 else f (a/(1-x))))/2

theorem optNonneg (n : ℕ) (a : ℝ) : 0 ≤ opt n a := by unfold opt; positivity

theorem optLeOne (n : ℕ) (a : ℝ) : opt n a ≤ 1 := by
  unfold opt
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast countsBound n a

theorem payScore (n : ℕ) (a x : ℝ) :
    pay (opt n) a x = score (counts n) (2^n) a x / (2:ℝ)^(n+1) := by
  unfold pay opt score
  split <;> split <;> push_cast <;> rw [pow_succ] <;> field_simp <;> ring

theorem optAttain (n : ℕ) (a : ℝ) : ∃ x : ℝ, 0<x ∧ opt (n+1) a = pay (opt n) a x := by
  obtain ⟨x,hx,he⟩ := countAttain n a
  exact ⟨x,hx, by rw [payScore,opt,he]⟩

theorem payLeOpt (n : ℕ) (a x : ℝ) (hx : 0 < x) : pay (opt n) a x ≤ opt (n+1) a := by
  rw [payScore,opt]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast scoreLe n a x hx

end AsymmetricGame

/-! ## Inverting the branch cutoffs -/

namespace AsymmetricGame
open OMA.S_mo_331250

def good : WithTop ℚ → Prop
  | none => True
  | some t => 0 ≤ t

theorem goodCombine {h t} (hh : good h) (ht : good t) : good (combine h t) := by
  cases h with
  | top => cases t <;> simp_all [combine,good]
  | coe h =>
    change 0 ≤ h at hh
    cases t with
    | top => change 0 ≤ 1+h; linarith
    | coe t =>
      change 0 ≤ t at ht
      change 0 ≤ min t (t*(1+h)/(1+t))
      exact le_min ht (by positivity)

theorem goodFold (l : List (WithTop ℚ)) (h : ∀ u ∈ l, good u) (v) (hv : good v) :
    good (l.foldl max v) := by
  induction l generalizing v with
  | nil => exact hv
  | cons x xs ih =>
    apply ih (fun u hu => h u (by simp [hu]))
    rcases le_total v x with hle|hle
    · rw [max_eq_right hle]; exact h _ (by simp)
    · rwa [max_eq_left hle]

theorem thresholdGood (n j : ℕ) : good (threshold n j) := by
  induction n generalizing j with
  | zero => rw [threshold]; split <;> trivial
  | succ n ih =>
    rw [threshold]
    dsimp only
    split
    · trivial
    · split
      · change (0 : ℚ) ≤ 0; rfl
      · apply goodFold _ _ _ (goodCombine (ih _) (ih _))
        intro u hu
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
        exact goodCombine (ih _) (ih _)

def feasible (a : ℝ) (h t : WithTop ℚ) :=
  ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (a ≤ x ∨ below (a-x) h) ∧ below (a/(1-x)) t

theorem finiteCut {a h t : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    a < min t (t*(1+h)/(1+t)) ↔
      ∃ x : ℝ, 0<x ∧ x<1 ∧ (a≤x ∨ a-x<h) ∧ a/(1-x)<t := by
  constructor
  · intro H
    obtain ⟨hat,htop⟩ := lt_min_iff.mp H
    have ht0 : 0<t := by linarith
    have htop' := (lt_div_iff₀ (show 0<1+t by linarith)).mp htop
    have hb : 0 < 1-a/t := by have := (div_lt_one ht0).mpr hat; linarith
    have ha0 : 0<a/t := div_pos ha ht0
    have hab : a-h < 1-a/t := by
      have hm : a/t < 1-(a-h) := (div_lt_iff₀ ht0).2 (by nlinarith)
      linarith
    have hu : max 0 (a-h) < 1-a/t := max_lt hb hab
    let x := (max 0 (a-h)+(1-a/t))/2
    have hx : max 0 (a-h)<x := by dsimp [x]; linarith
    have hxu : x<1-a/t := by dsimp [x]; linarith
    have hx0 := lt_of_le_of_lt (le_max_left 0 (a-h)) hx
    have hx1 : x<1 := by linarith
    refine ⟨x,hx0,hx1,Or.inr ?_,(div_lt_iff₀ (by linarith)).2 ?_⟩
    · have := lt_of_le_of_lt (le_max_right 0 (a-h)) hx; linarith
    · have hd : a/t < 1-x := by linarith
      have := (div_lt_iff₀ ht0).mp hd
      nlinarith
  · rintro ⟨x,hx0,hx1,hhead,htail⟩
    have hax : a ≤ h+x := by rcases hhead with hh'|hh' <;> linarith
    have hat := (div_lt_iff₀ (show 0<1-x by linarith)).mp htail
    apply lt_min
    · nlinarith [mul_nonneg ht hx0.le]
    · apply (lt_div_iff₀ (by linarith)).2
      nlinarith [mul_nonneg ht (sub_nonneg.mpr hax)]

theorem belowCombine {a : ℝ} (ha : 0 < a) (h t : WithTop ℚ)
    (hh : good h) (ht : good t) : below a (combine h t) ↔ feasible a h t := by
  cases h with
  | top =>
    cases t with
    | top =>
      exact ⟨fun _ => ⟨1/2,by norm_num,by norm_num,Or.inr trivial,trivial⟩,fun _ => trivial⟩
    | coe t =>
      change a < (t:ℝ) ↔ ∃ x : ℝ, 0<x ∧ x<1 ∧ (a≤x ∨ True) ∧ a/(1-x)<t
      constructor
      · intro hat
        have ht0 : (0:ℝ)<t := ha.trans hat
        have hu := (div_lt_one ht0).mpr hat
        have hl := div_pos ha ht0
        let x := (1-a/t)/2
        have hx0 : 0<x := by dsimp [x]; linarith
        have hx1 : x<1 := by dsimp [x]; linarith
        refine ⟨x,hx0,hx1,Or.inr trivial,(div_lt_iff₀ (by linarith)).2 ?_⟩
        have hd : a/t<1-x := by dsimp [x]; linarith
        have := (div_lt_iff₀ ht0).mp hd
        nlinarith
      · rintro ⟨x,hx0,hx1,_,htail⟩
        have := (div_lt_iff₀ (show 0<1-x by linarith)).mp htail
        have hn : (0:ℝ)≤t := by exact_mod_cast (show (0:ℚ)≤t from ht)
        nlinarith [mul_nonneg hn hx0.le]
  | coe h =>
    have hh' : (0:ℝ) ≤ h := by exact_mod_cast (show (0:ℚ)≤h from hh)
    cases t with
    | top =>
      change a < ((1+h:ℚ):ℝ) ↔ ∃ x : ℝ, 0<x ∧ x<1 ∧ (a≤x ∨ a-x<h) ∧ True
      push_cast
      constructor
      · intro H
        have hm : max 0 (a-h)<1 := max_lt zero_lt_one (by linarith)
        let x := (max 0 (a-h)+1)/2
        have hl : max 0 (a-h)<x := by dsimp [x]; linarith
        have hu : x<1 := by dsimp [x]; linarith
        exact ⟨x,(le_max_left _ _).trans_lt hl,hu,Or.inr (by have := (le_max_right _ _).trans_lt hl; linarith),trivial⟩
      · rintro ⟨x,_,hx,hx',_⟩
        rcases hx' with h1|h1 <;> linarith
    | coe t =>
      change a < ((min t (t*(1+h)/(1+t)):ℚ):ℝ) ↔
        ∃ x : ℝ, 0<x ∧ x<1 ∧ (a≤x ∨ a-x<h) ∧ a/(1-x)<t
      push_cast
      apply finiteCut ha hh'
      exact_mod_cast (show (0:ℚ)≤t from ht)

end AsymmetricGame

/-! ## From finite horizons to stationary stakes -/

namespace AsymmetricGame
open OMA.S_mo_331250

theorem payAdd {f g : ℝ → ℝ} {c : ℝ} (hc : 0≤c) (h : ∀ a, f a ≤ g a+c)
    (a x : ℝ) : pay f a x ≤ pay g a x+c := by
  unfold pay
  have h1 := h (a-x)
  have h2 := h (a/(1-x))
  split <;> split <;> linarith

theorem winNonneg (s : ℝ → ℝ) (n : ℕ) (a : ℝ) : 0 ≤ winBy s n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [winBy]
    have h1 := ih (a-s a)
    have h2 := ih (a/(1-s a))
    split <;> split <;> linarith

theorem winLeOne (s : ℝ → ℝ) (n : ℕ) (a : ℝ) : winBy s n a ≤ 1 := by
  induction n generalizing a with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [winBy]
    have h1 := ih (a-s a)
    have h2 := ih (a/(1-s a))
    split <;> split <;> linarith

theorem winLePolicy (s : ℝ → ℝ) (n : ℕ) (a : ℝ) : winBy s n a ≤ policyValue s a := by
  apply le_csSup (a := winBy s n a) (show BddAbove (Set.range fun j => winBy s j a) from ?_) ⟨n,rfl⟩
  exact ⟨1, by rintro _ ⟨i,rfl⟩; exact winLeOne _ _ _⟩

theorem policyLeOne (s : ℝ → ℝ) (a : ℝ) : policyValue s a ≤ 1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i,rfl⟩
  exact winLeOne _ _ _

theorem policyLeGame {s : ℝ → ℝ} (hs : Admissible s) (a : ℝ) :
    policyValue s a ≤ gameValue a := by
  apply le_csSup (s:={p | ∃ s, Admissible s ∧ p=policyValue s a}) ?_ ⟨s,hs,rfl⟩
  exact ⟨1, by rintro _ ⟨t,_,rfl⟩; exact policyLeOne t a⟩

noncomputable def potential (N : ℕ) (e a : ℝ) : ℝ :=
  (Finset.range (N+1)).sup' (by simp) fun n => opt n a - n*e

theorem lePotential (N n : ℕ) (hn : n≤N) (e a : ℝ) :
    opt n a - n*e ≤ potential N e a :=
  Finset.le_sup' (fun i => opt i a - i*e) (Finset.mem_range.mpr (show n < N+1 by omega))

theorem potentialLeOne (N : ℕ) {e : ℝ} (he : 0 ≤ e) (a : ℝ) :
    potential N e a ≤ 1 := by
  apply Finset.sup'_le _ _ (fun n _ => ?_)
  have := optLeOne n a
  have : 0 ≤ (n:ℝ)*e := by positivity
  linarith

theorem potentialAction (N : ℕ) {e : ℝ} (he : 0 < e) (a : ℝ) :
    ∃ x : ℝ, 0<x ∧ (0 < potential N e a → potential N e a ≤ pay (potential N e) a x-e) := by
  by_cases h : 0 < potential N e a
  · obtain ⟨i,hi,hev⟩ := Finset.exists_mem_eq_sup' (s:=Finset.range (N+1))
      (by simp) (fun n => opt n a - n*e)
    change potential N e a = opt i a - i*e at hev
    have hil := Finset.mem_range.mp hi
    cases i with
    | zero =>
      simp [opt,counts] at hev
      linarith
    | succ n =>
      obtain ⟨x,hx,heq⟩ := optAttain n a
      refine ⟨x,hx,fun _ => ?_⟩
      have hpay := payAdd (c:=(n:ℝ)*e) (by positivity)
        (f:=opt n) (g:=potential N e)
        (by intro r; have := lePotential N n (by omega) e r; linarith) a x
      rw [hev,heq]
      push_cast
      linarith
  · exact ⟨1,one_pos,fun hh => (h hh).elim⟩

theorem potentialLeGame (N : ℕ) {e : ℝ} (he : 0 < e) (a : ℝ) :
    potential N e a ≤ gameValue a := by
  choose s hs hact using potentialAction N he
  have bound : ∀ j r, potential N e r ≤ winBy s j r + max (1-(j:ℝ)*e) 0 := by
    intro j
    induction j with
    | zero => intro r; simpa [winBy] using potentialLeOne N he.le r
    | succ j ih =>
      intro r
      have hw := winNonneg s (j+1) r
      by_cases hp : 0 < potential N e r
      · have h := hact r hp
        have hpay := payAdd (le_max_right (1-(j:ℝ)*e) 0) ih r (s r)
        have hid : pay (fun t => winBy s j t) r (s r) = winBy s (j+1) r := rfl
        rw [hid] at hpay
        push_cast
        rcases le_total (1-(j:ℝ)*e) 0 with hle|hle
        · rw [max_eq_right hle] at hpay
          have := le_max_right (1-((j:ℝ)+1)*e) 0
          linarith
        · rw [max_eq_left hle] at hpay
          have := le_max_left (1-((j:ℝ)+1)*e) 0
          nlinarith
      · have hh := le_max_right (1-((j+1:ℕ):ℝ)*e) 0
        linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (1/e)
  have hj' := (div_lt_iff₀ he).mp hj
  have h := bound j a
  rw [max_eq_right (by linarith : 1-(j:ℝ)*e ≤ 0),add_zero] at h
  exact (h.trans (winLePolicy s j a)).trans (policyLeGame (fun r _ => hs r) a)

theorem optLeGame (n : ℕ) (a : ℝ) : opt n a ≤ gameValue a := by
  by_contra! h
  let e := (opt n a-gameValue a)/((n:ℝ)+1)
  have he : 0<e := div_pos (by linarith) (by positivity)
  have h1 := lePotential n n le_rfl e a
  have h2 := potentialLeGame n he a
  have heq : e*((n:ℝ)+1)=opt n a-gameValue a := by
    dsimp [e]
    field_simp
  nlinarith

theorem winLeOpt {s : ℝ → ℝ} (hs : Admissible s) (n : ℕ) {a : ℝ} (ha : 0<a) :
    winBy s n a ≤ opt n a := by
  induction n generalizing a with
  | zero => simp [winBy,opt,counts]
  | succ n ih =>
    apply le_trans _ (payLeOpt n a (s a) (hs a ha))
    change pay (fun t => winBy s n t) a (s a) ≤ pay (opt n) a (s a)
    unfold pay
    split <;> rename_i hh <;> split <;> rename_i ht
    · rfl
    · have := ih (a:=a/(1-s a)) (div_pos ha (by linarith)); linarith
    · have := ih (a:=a-s a) (by linarith); linarith
    · have := ih (a:=a-s a) (by linarith)
      have := ih (a:=a/(1-s a)) (div_pos ha (by linarith))
      linarith

theorem stationaryValue (a : ℝ) (ha : 0<a) :
    gameValue a = sSup (Set.range fun n => opt n a) := by
  apply le_antisymm
  · apply csSup_le (show (Set.ofPred fun p => ∃ s, Admissible s ∧ p=policyValue s a).Nonempty
      from ⟨_,fun _ => 1,fun _ _ => one_pos,rfl⟩)
    rintro _ ⟨s,hs,rfl⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    apply (winLeOpt hs n ha).trans
    apply le_csSup (s:=Set.range fun k => opt k a) ?_ ⟨n,rfl⟩
    exact ⟨1,by rintro _ ⟨k,rfl⟩; exact optLeOne k a⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact optLeGame n a

end AsymmetricGame

/-! ## Evaluation of the threshold table -/

namespace AsymmetricGame
open OMA.S_mo_331250

theorem belowMono {a : ℝ} {u v : WithTop ℚ} (h : u ≤ v) (hu : below a u) : below a v := by
  cases v with
  | top => trivial
  | coe v =>
    cases u with
    | top => simp at h
    | coe u =>
      change a < (u:ℝ) at hu
      change a < (v:ℝ)
      exact hu.trans_le (by exact_mod_cast WithTop.coe_le_coe.mp h)

theorem belowMax (a : ℝ) (u v : WithTop ℚ) :
    below a (max u v) ↔ below a u ∨ below a v := by
  rcases le_total u v with h|h
  · rw [max_eq_right h]; exact ⟨Or.inr,fun h' => h'.elim (belowMono h) id⟩
  · rw [max_eq_left h]; exact ⟨Or.inl,fun h' => h'.elim id (belowMono h)⟩

theorem belowFold (a : ℝ) (l : List (WithTop ℚ)) (v : WithTop ℚ) :
    below a (l.foldl max v) ↔ below a v ∨ ∃ u ∈ l, below a u := by
  induction l generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,belowMax]
    simp only [List.mem_cons]
    grind

theorem nextThreshold {n j : ℕ} (hj : 2^n < j) (hj' : j ≤ 2*2^n) (a : ℝ) :
    below a (threshold (n+1) j) ↔ ∃ i, j-2^n ≤ i ∧ i ≤ 2^n ∧
      below a (combine (threshold n i) (threshold n (j-i))) := by
  rw [threshold]
  dsimp only
  rw [if_neg (by omega),if_neg (by omega),belowFold]
  constructor
  · rintro (h|⟨z,hz,h⟩)
    · refine ⟨j-2^n,le_rfl,by omega,?_⟩
      rwa [show j-(j-2^n)=2^n by omega]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
      have hh := List.mem_range.mp hu
      exact ⟨_,by omega,by omega,h⟩
  · rintro ⟨i,hi,hi',hb⟩
    right
    refine ⟨_,List.mem_map.mpr ⟨i-(j-2^n),List.mem_range.mpr (by omega),rfl⟩,?_⟩
    simpa only [show j-2^n+(i-(j-2^n))=i by omega] using hb

noncomputable def heads (n : ℕ) (a x : ℝ) : ℕ := if a≤x then 2^n else counts n (a-x)
noncomputable def tails (n : ℕ) (a x : ℝ) : ℕ := if 1≤x then 0 else counts n (a/(1-x))

theorem headsBound (n : ℕ) (a x : ℝ) : heads n a x ≤ 2^n := by
  unfold heads; split <;> first | rfl | exact countsBound _ _

theorem tailsBound (n : ℕ) (a x : ℝ) : tails n a x ≤ 2^n := by
  unfold tails; split <;> first | exact Nat.zero_le _ | exact countsBound _ _

theorem splitFeasible {a : ℝ} (ha : 0<a) {n i q : ℕ} (hi : i≤2^n) (hq : q≤2^n) (hq' : 0<q)
    (ih : ∀ r : ℝ, 0<r → ∀ j ≤ 2^n, j ≤ counts n r ↔ below r (threshold n j)) :
    feasible a (threshold n i) (threshold n q) ↔
      ∃ x : ℝ, 0<x ∧ i ≤ heads n a x ∧ q ≤ tails n a x := by
  constructor
  · rintro ⟨x,hx,hx1,hh,ht⟩
    refine ⟨x,hx,?_,?_⟩
    · unfold heads
      split <;> rename_i hax
      · exact hi
      · apply (ih _ (by linarith) _ hi).2
        exact hh.resolve_left hax
    · rw [tails,if_neg (by linarith)]
      exact (ih _ (div_pos ha (by linarith)) _ hq).2 ht
  · rintro ⟨x,hx,hh,ht⟩
    have hxt : x < 1 := by
      by_contra! h
      rw [tails,if_pos h] at ht
      omega
    refine ⟨x,hx,hxt,?_,?_⟩
    · by_cases hax : a≤x
      · exact Or.inl hax
      · rw [heads,if_neg hax] at hh
        exact Or.inr ((ih _ (by linarith) _ hi).1 hh)
    · rw [tails,if_neg (by linarith)] at ht
      exact (ih _ (div_pos ha (by linarith)) _ hq).1 ht

theorem thresholdCounts (n : ℕ) :
    ∀ a : ℝ, 0<a → ∀ j ≤ 2^n, j ≤ counts n a ↔ below a (threshold n j) := by
  induction n with
  | zero =>
    intro a ha j _
    by_cases hj : j=0
    · subst j; exact ⟨fun _ => trivial,fun _ => Nat.zero_le _⟩
    · rw [threshold,if_neg hj]
      change j ≤ 0 ↔ a < ((0:ℚ):ℝ)
      exact ⟨fun h => (hj (by omega)).elim,fun h => (not_lt_of_ge ha.le (by simpa using h)).elim⟩
  | succ n ih =>
    intro a ha j hj
    rw [pow_succ'] at hj
    by_cases hsmall : j≤2^n
    · have hh : below a (threshold (n+1) j) := by
        rw [threshold]; dsimp only; rw [if_pos hsmall]; trivial
      have hx : 0 < max a 1 := ha.trans_le (le_max_left ..)
      have hpay := scoreLe n a (max a 1) hx
      rw [score,if_pos (le_max_left ..),if_pos (le_max_right ..),Nat.add_zero] at hpay
      exact ⟨fun _ => hh,fun _ => hsmall.trans hpay⟩
    · rw [nextThreshold (by omega) hj]
      constructor
      · intro hjc
        obtain ⟨x,hx,hatt⟩ := countAttain n a
        rw [hatt] at hjc
        change j ≤ heads n a x + tails n a x at hjc
        let i := heads n a x
        have hi : i ≤ 2^n := headsBound .. 
        have hq : j-i ≤ 2^n := by have ht := tailsBound n a x; dsimp [i]; omega
        have hq' : 0 < j-i := by omega
        refine ⟨i,by omega,hi,?_⟩
        apply (belowCombine ha _ _ (thresholdGood ..) (thresholdGood ..)).2
        apply (splitFeasible ha hi hq hq' ih).2
        exact ⟨x,hx,le_rfl,by dsimp [i]; omega⟩
      · rintro ⟨i,hi,hi',hb⟩
        have hf := (belowCombine ha _ _ (thresholdGood ..) (thresholdGood ..)).1 hb
        obtain ⟨x,hx,hhead,htail⟩ :=
          (splitFeasible ha hi' (q:=j-i) (by omega) (by omega) ih).1 hf
        apply le_trans _ (scoreLe n a x hx)
        change j ≤ heads n a x + tails n a x
        omega

theorem tableOpt (n : ℕ) {a : ℝ} (ha : 0<a) : tableValue n a = opt n a := by
  classical
  have h : (Finset.range (2^n)).filter (fun i => below a (threshold n (i+1))) =
      Finset.range (counts n a) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hi,hb⟩
      have := (thresholdCounts n a ha (i+1) (by omega)).2 hb
      omega
    · intro hi
      have hk := countsBound n a
      exact ⟨by omega,(thresholdCounts n a ha (i+1) (by omega)).1 (by omega)⟩
  unfold tableValue opt
  rw [h,Finset.card_range]

end AsymmetricGame

/-! ## The stationary game value -/

theorem OMA.solution : type_of% @OMA.S_mo_331250.main := by
  intro a ha
  rw [AsymmetricGame.stationaryValue a ha]
  simp_rw [AsymmetricGame.tableOpt _ ha]
