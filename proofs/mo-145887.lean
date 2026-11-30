import OMAStatements.S_mo_145887

/-!
# Stopped binary words modulo an arbitrary positive integer

Source: https://mathoverflow.net/questions/145887
Credit: @Brean0

The series of weighted residue transitions for avoiding words and first-hit
words have two decompositions. Appending a single letter gives the first.
Appending the pattern and splitting at its earliest occurrence gives the
second, indexed by its nonempty borders. Together these identities exhibit
the first-hit matrix as the inverse of the explicit border matrix.
-/

/-! ## Binary values and the terminal copy of the pattern -/

namespace PatternCoin

open OMA.S_mo_145887

theorem value_snoc (s : List Bool) (b : Bool) :
    binaryValue (s++[b])=2*binaryValue s+(if b then 1 else 0) := by
  simp [binaryValue]

theorem value_append (s t : List Bool) :
    binaryValue (s++t) = 2^t.length*binaryValue s + binaryValue t := by
  induction t using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton t b ih =>
    rw [← List.append_assoc,value_snoc,value_snoc,ih]
    simp only [List.length_append,List.length_singleton,pow_succ]
    ring

theorem value_bound (s : List Bool) : binaryValue s<2^s.length := by
  induction s using List.reverseRecOn with
  | nil => decide
  | append_singleton s b ih =>
    rw [value_snoc]
    simp only [List.length_append,List.length_singleton,pow_succ]
    cases b <;> simp <;> omega

theorem value_zero {s : List Bool} (h:binaryValue s=0) :
    s=List.replicate s.length false := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s b ih =>
    rw [value_snoc] at h
    have hs : binaryValue s=0 := by omega
    have hb : b=false := by cases b <;> simp at h ⊢
    rw [hb,List.length_append,List.length_singleton,List.replicate_succ']
    exact congrArg (·++[false]) (ih hs)

theorem endsWith_iff (s w : List Bool) :
    endsWith s w=true ↔ ∃ p, s=p++w := by
  simp only [endsWith,decide_eq_true_eq]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨s.take (s.length-w.length),(List.take_append_drop ..).symm.trans (congrArg (s.take (s.length-w.length) ++ ·) h)⟩
  · rintro ⟨p,rfl⟩
    simp

theorem firstHit_iff (w s : List Bool) : firstHit w s=true ↔
    endsWith s w=true ∧ ∀ j<s.length, endsWith (s.take j) w=false := by
  simp [firstHit,List.all_eq_true]

theorem hit_self (w : List Bool) : firstHit w w=true := by
  apply (firstHit_iff ..).mpr
  refine ⟨(endsWith_iff ..).mpr ⟨[],rfl⟩,?_⟩
  intro j hj
  simp [endsWith,List.length_take,Nat.min_eq_left hj.le,show ¬w.length≤j by omega]

theorem hit_suffix {w s : List Bool} (hit:firstHit w s=true) : ∃ p, s=p++w :=
  (endsWith_iff ..).mp ((firstHit_iff ..).mp hit).1

theorem two_dvd_iff {w s : List Bool} (hit:firstHit w s=true) {v:ℕ} (hv:v≤w.length) :
    2^v∣binaryValue s ↔ 2^v∣binaryValue w := by
  obtain ⟨p,rfl⟩ := hit_suffix hit
  rw [value_append]
  have hdiv : 2^v ∣ 2^w.length*binaryValue p := dvd_mul_of_dvd_left (pow_dvd_pow 2 hv) _
  exact Nat.dvd_add_right hdiv

theorem high_forces_zero {w s : List Bool} (hit:firstHit w s=true) {v:ℕ} (hv:w.length<v)
    (hd:2^v∣binaryValue s) : binaryValue w=0 := by
  have dw := (two_dvd_iff hit (le_refl _)).mp ((pow_dvd_pow 2 hv.le).trans hd)
  have bound := value_bound w
  by_contra! nonzero
  have := Nat.le_of_dvd (by omega : 0<binaryValue w) dw
  omega

theorem high_hit {w s : List Bool} (_hw:w≠[]) (hit:firstHit w s=true) {v:ℕ}
    (hv:w.length<v) (hd:2^v∣binaryValue s) : s=w := by
  have zero := high_forces_zero hit hv hd
  obtain ⟨p,rfl⟩ := hit_suffix hit
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p b _ =>
    have hp : 2∣binaryValue (p++[b]) := by
      have hfull : 2^(w.length+1)∣binaryValue ((p++[b])++w) :=
        (pow_dvd_pow 2 (by omega)).trans hd
      rw [value_append,zero,Nat.add_zero,pow_succ] at hfull
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0<2^w.length)).1 hfull
    have hb : b=false := by
      rw [value_snoc] at hp
      cases b <;> simp_all
    subst b
    have shift : ([false]++w) = w++[false] := by
      let m := w.length
      calc
        [false]++w = [false]++List.replicate m false := congrArg ([false]++·) (value_zero zero)
        _ = List.replicate (m+1) false := (List.replicate_succ ..).symm
        _ = List.replicate m false++[false] := List.replicate_succ' ..
        _ = w++[false] := congrArg (·++[false]) (value_zero zero).symm
    have ht := ((firstHit_iff ..).mp hit).2 (p.length+w.length) (by simp)
    have take : (((p++[false])++w).take (p.length+w.length)) = p++w := by
      rw [List.append_assoc,shift,← List.append_assoc,← List.length_append]
      exact List.take_left
    rw [take] at ht
    have yes := (endsWith_iff (p++w) w).mpr ⟨p,rfl⟩
    simp_all

end PatternCoin

/-! ## Reduction to the odd part of the modulus -/

namespace PatternCoin
open OMA.S_mo_145887

lemma mass_congr (w:List Bool) (A B n:ℕ)
    (h:∀ xs, firstHit w xs=true → (A∣binaryValue xs ↔ B∣binaryValue xs)) :
    firstHitMass w A n = firstHitMass w B n := by
  unfold firstHitMass
  congr 2
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro f _
  exact and_congr_right (fun hit => h _ hit)

lemma mass_zero (w:List Bool) (k n:ℕ)
    (h:∀ (xs:List Bool), xs.length=n → firstHit w xs=true → ¬k∣binaryValue xs) :
    firstHitMass w k n = 0 := by
  have he : (Finset.univ.filter (fun f : Fin n→Bool =>
      firstHit w (List.ofFn f)=true ∧ k∣binaryValue (List.ofFn f))) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨hit,hd⟩ := (Finset.mem_filter.mp hf).2
    exact h (List.ofFn f) (List.length_ofFn ..) hit hd
  simp [firstHitMass,he]

lemma exact_word_mass (w : List Bool) (k:ℕ) (hd:k∣binaryValue w)
    (only : ∀ s, firstHit w s=true → k∣binaryValue s → s=w) :
    HasSum (firstHitMass w k) (1/(2:ℝ)^w.length) := by
  classical
  have value : ∀ n, firstHitMass w k n = if n=w.length then 1/(2:ℝ)^w.length else 0 := by
    intro n
    split
    next he =>
      subst n
      have heq : (Finset.univ.filter (fun f : Fin w.length→Bool =>
          firstHit w (List.ofFn f)=true ∧ k∣binaryValue (List.ofFn f))) = {w.get} := by
        ext f
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        constructor
        · rintro ⟨hf,hdiv⟩
          exact List.ofFn_injective (by rw [List.ofFn_get]; exact only _ hf hdiv)
        · rintro rfl
          rw [List.ofFn_get]
          exact ⟨hit_self _,hd⟩
      simp [firstHitMass,heq]
    next ne =>
      apply mass_zero
      intro s hs hit hdiv
      exact ne (hs ▸ congrArg List.length (only s hit hdiv))
  rw [show firstHitMass w k = _ from funext value]
  exact hasSum_ite_eq .. 

/-- Every positive modulus reduces to its odd part, with the all-zero stopping
word as the single exception when the requested power of two exceeds its length. -/
theorem even_reduction (oddCase : ∀ (w:List Bool) (h:ℕ), w ≠ [] → Odd (h+1) →
      (borderMatrix h w).det ≠ 0 ∧ HasSum (firstHitMass w (h+1)) (oddProbability h w : ℝ)) :
    type_of% @OMA.S_mo_145887.main := by
  intro w v h hw ho
  obtain ⟨nonsing,prob⟩ := oddCase w h hw ho
  refine ⟨nonsing,?_⟩
  by_cases small : v≤w.length
  · by_cases divides : 2^v∣binaryValue w
    · have same (n) : firstHitMass w (2^v*(h+1)) n = firstHitMass w (h+1) n := by
        apply mass_congr
        intro s hit
        have hc : Nat.Coprime (2^v) (h+1) := (Nat.coprime_two_left.mpr ho).pow_left _
        constructor
        · exact fun hdiv => (dvd_mul_left ..).trans hdiv
        · exact fun hdiv => hc.mul_dvd_of_dvd_of_dvd ((two_dvd_iff hit small).mpr divides) hdiv
      rw [show firstHitMass w (2^v*(h+1)) = _ from funext same]
      simpa only [probabilityRule,if_pos small,if_pos divides] using prob
    · have zero (n) : firstHitMass w (2^v*(h+1)) n=0 := by
        apply mass_zero
        intro s _ hit hdiv
        exact divides ((two_dvd_iff hit small).mp ((dvd_mul_right ..).trans hdiv))
      rw [show firstHitMass w (2^v*(h+1)) = _ from funext zero]
      simp [probabilityRule,small,divides]
  · by_cases zero : binaryValue w=0
    · have has := exact_word_mass w (2^v*(h+1)) (by rw [zero]; exact dvd_zero _)
        (fun s hit hdiv => high_hit hw hit (by omega) ((dvd_mul_right ..).trans hdiv))
      simpa [probabilityRule,small,zero] using has
    · have none (n) : firstHitMass w (2^v*(h+1)) n=0 := by
        apply mass_zero
        intro s _ hit hdiv
        exact zero (high_forces_zero hit (by omega) ((dvd_mul_right ..).trans hdiv))
      rw [show firstHitMass w (2^v*(h+1)) = _ from funext none]
      simp [probabilityRule,small,zero]

end PatternCoin

/-! ## First occurrences and the border decomposition -/

namespace PatternCoin
open OMA.S_mo_145887

def Avoid (w x : List Bool) : Prop := ∀ j≤x.length, endsWith (x.take j) w=false

theorem avoid_earlier {w x : List Bool} (hit:firstHit w x=true) {j:ℕ} (hj:j<x.length) :
    Avoid w (x.take j) := by
  intro i hi
  have hij:i≤j := hi.trans (List.length_take_le ..)
  simpa only [List.take_take,Nat.min_eq_left hij] using (firstHit_iff ..).mp hit |>.2 i (by omega)

theorem earliest {w s : List Bool} (ending:endsWith s w=true) :
    ∃ q ≤ s.length, firstHit w (s.take q)=true := by
  classical
  have hex : ∃ q : ℕ, q ≤ s.length ∧ endsWith (s.take q) w=true :=
    ⟨s.length,le_rfl,by simpa using ending⟩
  let q := Nat.find hex
  have hq := Nat.find_spec hex
  refine ⟨q,hq.1,(firstHit_iff ..).mpr ⟨hq.2,?_⟩⟩
  intro j hj
  have hql : q ≤ s.length := hq.1
  have hlen : (s.take q).length=q := by simp [hql]
  rw [hlen] at hj
  rw [List.take_take,Nat.min_eq_left hj.le]
  cases he : endsWith (s.take j) w
  · rfl
  · exact False.elim (Nat.find_min hex hj ⟨by omega,he⟩)

theorem compatible_hits {w x y p q : List Bool}
    (hx:firstHit w x=true) (hy:firstHit w y=true) (eq:x++p=y++q) : x=y := by
  have le (x y p q : List Bool) (hx:firstHit w x=true) (hy:firstHit w y=true)
      (eq:x++p=y++q) (hlen:x.length≤y.length) : x=y := by
    have he := congrArg (List.take x.length) eq
    rw [List.take_append_length,List.take_append_of_le_length hlen] at he
    rcases eq_or_lt_of_le hlen with same|lt
    · rwa [same,List.take_length] at he
    · have no := (firstHit_iff ..).mp hy |>.2 x.length lt
      rw [← he,(firstHit_iff ..).mp hx |>.1] at no
      contradiction
  rcases le_total x.length y.length with h|h
  · exact le x y p q hx hy eq h
  · exact (le y x q p hy hx eq.symm h).symm

/-- A word free of the pattern followed by the pattern decomposes uniquely
into a first-hit word and the suffix following one of the pattern's borders. -/
theorem overlap_forward {w u : List Bool} (av:Avoid w u) :
    ∃! z : List Bool × ℕ, firstHit w z.1=true ∧ z.2∈borders w ∧ u++w=z.1++w.drop z.2 := by
  have he : endsWith (u++w) w=true := (endsWith_iff ..).mpr ⟨u,rfl⟩
  obtain ⟨q,hq,hit⟩ := earliest he
  have hlast := (firstHit_iff ..).mp hit |>.1
  have longer : u.length<q := by
    by_contra! bad
    rw [List.take_append_of_le_length bad,av q bad] at hlast
    contradiction
  let b:=q-u.length
  have hbound : b≤w.length := by simp only [List.length_append] at hq; dsimp [b]; omega
  have hpos : 0<b := by dsimp [b]; omega
  have hq' : q=u.length+b := by dsimp [b]; omega
  rw [hq',List.take_length_add_append] at hit hlast
  have lenb : (w.take b).length=b := by simp [Nat.min_eq_left hbound]
  obtain ⟨z,eq⟩ := (endsWith_iff ..).mp hlast
  have lens := congrArg List.length eq
  simp only [List.length_append,lenb] at lens
  have suffix := congrArg (List.drop u.length) eq
  rw [List.drop_left] at suffix
  rw [show u.length=z.length+(w.length-b) by omega,List.drop_length_add_append] at suffix
  have hb : b∈borders w := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,hbound⟩,suffix⟩
  let x := u++w.take b
  have decomposition : u++w=x++w.drop b := by simp [x,List.append_assoc]
  refine ⟨(x,b),⟨hit,hb,decomposition⟩,?_⟩
  rintro ⟨x',b'⟩ ⟨hit',hob,eq'⟩
  have hsame : x'=x := compatible_hits hit' hit (eq'.symm.trans decomposition)
  have sizes := congrArg List.length (eq'.symm.trans decomposition)
  simp only [List.length_append,List.length_drop,hsame] at sizes
  have hb' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hob).1).2
  exact Prod.ext hsame (by omega)

/-- The converse to the border decomposition determines the avoiding prefix. -/
theorem overlap_backward {w x : List Bool} (hit:firstHit w x=true) {b:ℕ} (hb:b∈borders w) :
    ∃! u : List Bool, Avoid w u ∧ u++w=x++w.drop b := by
  obtain ⟨bb,be⟩ := Finset.mem_filter.mp hb
  obtain ⟨hp,hm⟩ := Finset.mem_Icc.mp bb
  obtain ⟨p,hp'⟩ := hit_suffix hit
  let u:=p++w.take (w.length-b)
  have decomp : x=u++w.take b := by
    calc
      x = p++w := hp'
      _ = (p++w.take (w.length-b))++w.drop (w.length-b) := by simp [List.append_assoc]
      _ = u++w.take b := by rw [← be]
  have small : u.length<x.length := by
    rw [decomp]
    simp only [List.length_append,List.length_take]
    omega
  have hu := avoid_earlier hit small
  have taken : x.take u.length=u := by rw [decomp,List.take_append_length]
  rw [taken] at hu
  have eq : u++w=x++w.drop b := by rw [decomp]; simp only [List.append_assoc,List.take_append_drop]
  refine ⟨u,⟨hu,eq⟩,?_⟩
  rintro z ⟨_,hz⟩
  exact List.append_cancel_right (hz.trans eq.symm)

end PatternCoin

/-! ## The border bijection and summability of the cylinder masses -/

namespace PatternCoin
open OMA.S_mo_145887

abbrev Av (w : List Bool) := {x : List Bool // Avoid w x}
abbrev Hit (w : List Bool) := {x : List Bool // firstHit w x=true}
abbrev Bor (w : List Bool) := {b : ℕ // b∈borders w}

lemma is_code (w : List Bool) (hw : w ≠ []) (C : Finset (List Bool))
    (hC : ∀ x∈C, firstHit w x=true) : InformationTheory.UniquelyDecodable (C : Set (List Bool)) := by
  have ne (x:List Bool) (hx:x∈C) : x≠[] := by
    obtain ⟨p,he⟩ := hit_suffix (hC x hx)
    rintro rfl
    have := congrArg List.length he
    simp at this
    exact hw (List.length_eq_zero_iff.mp (by omega))
  intro L
  induction L with
  | nil =>
    rintro (_|⟨y,ys⟩) _ mem eq
    · rfl
    · simp only [List.flatten_nil,List.flatten_cons] at eq
      exact False.elim (ne y (mem y (by simp)) ((List.append_eq_nil_iff.mp eq.symm).1))
  | cons x xs ih =>
    rintro (_|⟨y,ys⟩) mem mem' eq
    · simp only [List.flatten_nil,List.flatten_cons] at eq
      exact False.elim (ne x (mem x (by simp)) (List.append_eq_nil_iff.mp eq).1)
    · simp only [List.flatten_cons] at eq
      have hy := compatible_hits (hC x (mem _ (by simp))) (hC y (mem' _ (by simp))) eq
      subst y
      exact congrArg (x :: ·) (ih ys (fun z hz => mem z (List.mem_cons_of_mem _ hz))
        (fun z hz => mem' z (List.mem_cons_of_mem _ hz)) (List.append_cancel_left eq))

noncomputable def weight (x:List Bool) : ℝ := (1/2:ℝ)^x.length

theorem hit_summable (w : List Bool) (hw:w≠[]) : Summable (fun x : Hit w => weight x.val) := by
  classical
  apply summable_of_sum_le (c:=1) (fun i => by unfold weight; positivity)
  intro S
  let e : Hit w ↪ List Bool := Function.Embedding.subtype _
  let C := S.map e
  have hC (x) (hx:x∈C) : firstHit w x=true := by
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hx
    exact z.prop
  have h := InformationTheory.kraft_mcmillan_inequality (is_code w hw C hC)
  simpa only [C,Finset.sum_map,Fintype.card_bool,weight,Nat.cast_ofNat,e,Function.Embedding.subtype_apply] using h

noncomputable def overlapMap (w:List Bool) (u:Av w) : Hit w × Bor w :=
  let z := (overlap_forward u.prop).exists.choose
  let h := (overlap_forward u.prop).exists.choose_spec
  (⟨z.1,h.1⟩,⟨z.2,h.2.1⟩)

theorem overlap_spec (w : List Bool) (u:Av w) :
    u.val++w=(overlapMap w u).1.val++w.drop (overlapMap w u).2.val :=
  (overlap_forward u.prop).exists.choose_spec.2.2

theorem overlap_bijective (w:List Bool) : Function.Bijective (overlapMap w) := by
  constructor
  · intro u v eq
    have hu := overlap_spec w u
    rw [eq,← overlap_spec] at hu
    exact Subtype.ext (List.append_cancel_right hu)
  · rintro ⟨x,b⟩
    obtain ⟨u,⟨hu,he⟩,_⟩ := overlap_backward x.prop b.prop
    let t : Av w := ⟨u,hu⟩
    have eq : ((overlapMap w t).1.val,(overlapMap w t).2.val) = (x.val,b.val) :=
      (overlap_forward hu).unique ⟨(overlapMap w t).1.prop,(overlapMap w t).2.prop,overlap_spec w t⟩
        ⟨x.prop,b.prop,he⟩
    exact ⟨t, Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))⟩

noncomputable def overlapEquiv (w : List Bool) : Av w ≃ Hit w × Bor w :=
  Equiv.ofBijective (overlapMap w) (overlap_bijective w)

lemma overlap_weight (w : List Bool) (u : Av w) : weight u.val =
    weight (overlapEquiv w u).1.val * (2:ℝ)^(overlapEquiv w u).2.val := by
  let z := overlapEquiv w u
  have he : u.val++w=z.1.val++w.drop z.2.val := overlap_spec w u
  have lens := congrArg List.length he
  simp only [List.length_append,List.length_drop] at lens
  have hbound := (Finset.mem_Icc.mp (Finset.mem_filter.mp z.2.prop).1).2
  have em : z.1.val.length=u.val.length+z.2.val := by omega
  change (1/2:ℝ)^u.val.length = (1/2:ℝ)^z.1.val.length*2^z.2.val
  rw [em,pow_add,mul_assoc,← mul_pow]
  norm_num

theorem av_summable (w:List Bool) (hw:w≠[]) : Summable (fun u : Av w => weight u.val) := by
  classical
  have g : Summable (fun z : Hit w × Bor w => weight z.1.val*(2:ℝ)^z.2.val) := by
    apply (summable_prod_of_nonneg (fun _ => by dsimp only; unfold weight; positivity)).mpr
    constructor
    · intro x; exact (hasSum_fintype _).summable
    · simpa only [tsum_fintype,← Finset.mul_sum] using
        (hit_summable w hw).mul_right (∑ b : Bor w, (2:ℝ)^b.val)
  have e := (overlapEquiv w).summable_iff.mpr g
  change Summable (fun u : Av w => weight (overlapEquiv w u).1.val * (2:ℝ)^(overlapEquiv w u).2.val) at e
  simpa only [← overlap_weight] using e

end PatternCoin

/-! ## Classification after one additional toss -/

namespace PatternCoin
open OMA.S_mo_145887

def endingWord (w : List Bool) : Av w ⊕ Hit w → List Bool := Sum.elim Subtype.val Subtype.val

def nextWord (w : List Bool) : Option (Av w × Bool) → List Bool
  | none => []
  | some (p,b) => p.val++[b]

lemma ending_inj (w : List Bool) : Function.Injective (endingWord w) := by
  have disj (x:Av w) (y:Hit w) (he:x.val=y.val) : False := by
    have h := x.prop x.val.length le_rfl
    rw [List.take_length,he,(firstHit_iff ..).mp y.prop |>.1] at h
    contradiction
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact False.elim (disj x y h)
  · exact False.elim (disj y x h.symm)
  · exact congrArg Sum.inr (Subtype.ext h)

lemma next_inj (w : List Bool) : Function.Injective (nextWord w) := by
  rintro (_|⟨x,a⟩) (_|⟨y,b⟩) h
  · rfl
  · simp [nextWord] at h
  · simp [nextWord] at h
  · change x.val++[a]=y.val++[b] at h
    have hr := congrArg List.reverse h
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at hr
    exact congrArg some (Prod.ext (Subtype.ext (List.reverse_inj.mp hr.2)) hr.1)

lemma classify_exists (w : List Bool) (hw:w≠[]) (z : Option (Av w × Bool)) :
    ∃! y : Av w ⊕ Hit w, endingWord w y=nextWord w z := by
  suffices H : ∃ y, endingWord w y=nextWord w z by
    obtain ⟨y,hy⟩ := H
    exact ⟨y,hy,fun t ht => ending_inj w (ht.trans hy.symm)⟩
  rcases z with _|⟨p,b⟩
  · refine ⟨Sum.inl ⟨[],?_⟩,rfl⟩
    intro j hj
    simp [endsWith,hw]
  · let s:=p.val++[b]
    have clean (j:ℕ) (hj:j<s.length) : endsWith (s.take j) w=false := by
      have hle : j≤p.val.length := by dsimp [s] at hj; simp at hj; omega
      rw [List.take_append_of_le_length hle]
      exact p.prop j hle
    cases he : endsWith s w
    · refine ⟨Sum.inl ⟨s,?_⟩,rfl⟩
      intro j hj
      rcases eq_or_lt_of_le hj with rfl|hlt
      · simpa using he
      · exact clean _ hlt
    · exact ⟨Sum.inr ⟨s,(firstHit_iff ..).mpr ⟨he,clean⟩⟩,rfl⟩

lemma recover_exists (w : List Bool) (y:Av w ⊕ Hit w) :
    ∃ z : Option (Av w × Bool), nextWord w z=endingWord w y := by
  let s:=endingWord w y
  have earlier (j:ℕ) (hj:j<s.length) : endsWith (s.take j) w=false := by
    cases y with
    | inl t => exact t.prop j hj.le
    | inr t => exact ((firstHit_iff ..).mp t.prop).2 j hj
  by_cases hn:s=[]
  · exact ⟨none,hn.symm⟩
  have last (s : List Bool) (h:s≠[]) : ∃ p b, s=p++[b] := by
    induction s using List.reverseRecOn with
    | nil => contradiction
    | append_singleton p b _ => exact ⟨p,b,rfl⟩
  obtain ⟨p,b,he⟩ := last s hn
  have hp : Avoid w p := by
    intro j hj
    have len : j<s.length := by rw [he]; simp; omega
    have hh := earlier j len
    rwa [he,List.take_append_of_le_length hj] at hh
  exact ⟨some (⟨p,hp⟩,b),he.symm⟩

noncomputable def letterEquiv (w:List Bool) (hw:w≠[]) : Option (Av w × Bool) ≃ Av w ⊕ Hit w :=
  let f := fun z => (classify_exists w hw z).exists.choose
  Equiv.ofBijective f (by
    have spec (z):endingWord w (f z)=nextWord w z := (classify_exists w hw z).exists.choose_spec
    constructor
    · intro x y eq
      apply next_inj w
      rw [← spec,← spec,eq]
    · intro y
      obtain ⟨z,hz⟩ := recover_exists w y
      exact ⟨z,ending_inj w ((spec z).trans hz)⟩)

theorem letter_spec (w:List Bool) (hw:w≠[]) (z : Option (Av w × Bool)) :
    endingWord w (letterEquiv w hw z)=nextWord w z :=
  (classify_exists w hw z).exists.choose_spec

end PatternCoin

/-! ## Weighted residue transitions and the integer border matrix -/

namespace PatternCoin
open OMA.S_mo_145887
open scoped BigOperators Fin.CommRing

abbrev Mat (h:ℕ) := Matrix (Fin (h+1)) (Fin (h+1)) ℝ

noncomputable def atom (h:ℕ) (f:Fin (h+1)→Fin (h+1)) (a:ℝ) : Mat h :=
  fun i j => if j=f i then a else 0

lemma atom_mul {h:ℕ} (f g : Fin (h+1)→Fin (h+1)) (a b:ℝ) :
    atom h f a * atom h g b = atom h (g ∘ f) (a*b) := by
  ext i j
  simp only [Matrix.mul_apply,atom,ite_mul,zero_mul,
    Function.comp_apply]
  by_cases hj : j=g (f i) <;> simp [hj]

lemma atom_id (h:ℕ) : atom h id 1=1 := by
  ext i j
  simp only [atom,id_eq,Matrix.one_apply,eq_comm]

def advance (h:ℕ) (s:List Bool) (r:Fin (h+1)) : Fin (h+1) :=
  2^s.length*r+(binaryValue s:Fin (h+1))

lemma advance_append (h:ℕ) (s t:List Bool) (r:Fin (h+1)) :
    advance h (s++t) r=advance h t (advance h s r) := by
  simp only [advance,List.length_append,pow_add,value_append,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  ring

noncomputable def T (h:ℕ) (s:List Bool) : Mat h := atom h (advance h s) (weight s)

lemma T_nil (h:ℕ) : T h []=1 := by
  have he : advance h []=id := by funext i; simp [advance,binaryValue]
  simpa [T,weight,he] using atom_id h

lemma T_append (h:ℕ) (s t:List Bool) : T h (s++t)=T h s*T h t := by
  rw [T,T,T,atom_mul]
  simp only [weight,List.length_append,pow_add]
  rw [show advance h (s++t)=advance h t ∘ advance h s from funext (advance_append h s t)]

lemma inverse_two (h:ℕ) (odd:Odd (h+1)) :
    (2:Fin (h+1)) * (((h+2)/2:ℕ):Fin (h+1)) = 1 := by
  obtain ⟨r,hr⟩ := odd
  have eq : 2*((h+2)/2)=h+1+1 := by omega
  calc
    _ = ((2*((h+2)/2):ℕ):Fin (h+1)) := by push_cast; rfl
    _ = 1 := by rw [eq,Nat.cast_add,Fin.natCast_self,Nat.cast_one,zero_add]

lemma undo_prefix (h:ℕ) (odd:Odd (h+1)) (w:List Bool) (b:ℕ) (hb:b≤w.length)
    (r:Fin (h+1)) : previousResidue h w b (advance h (w.take b) r)=r := by
  have len : (w.take b).length=b := by simp [hb]
  change ((((h+2)/2)^b:ℕ):Fin (h+1)) *
    ((2^(w.take b).length*r+(binaryValue (w.take b):Fin (h+1)))-(binaryValue (w.take b):Fin (h+1))) = r
  rw [len,add_sub_cancel_right,Nat.cast_pow,← mul_assoc,← mul_pow,mul_comm _ 2,
    inverse_two h odd,one_pow,one_mul]

noncomputable def rewind (h:ℕ) (w:List Bool) (b:ℕ) : Mat h :=
  atom h (previousResidue h w b) (2^b)

lemma prefix_rewind (h:ℕ) (odd:Odd (h+1)) (w:List Bool) (b:ℕ) (hb:b≤w.length) :
    T h (w.take b)*rewind h w b=1 := by
  rw [T,rewind,atom_mul]
  have f : previousResidue h w b ∘ advance h (w.take b)=id := by
    funext r
    exact undo_prefix h odd w b hb r
  rw [f]
  have len : (w.take b).length=b := by simp [hb]
  simp only [weight,len,← mul_pow]
  norm_num [atom_id]

noncomputable def Q (h:ℕ) : Mat h := T h [false]+T h [true]

lemma Q_entry (h:ℕ) (i j:Fin (h+1)) : Q h i j =
    (if j=2*i then 1/2 else 0)+(if j=2*i+1 then 1/2 else 0) := by
  simp [Q,T,atom,advance,weight,binaryValue,Matrix.add_apply]

lemma border_cast (h:ℕ) (w:List Bool) :
    (borderMatrix h w).map (Int.castRingHom ℝ) = (1:Mat h)+(∑ b : Bor w, rewind h w b.val)*(1-Q h) := by
  classical
  ext i j
  rw [Finset.sum_mul]
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.map_apply,eq_intCast,borderMatrix,Matrix.one_apply,
    Int.cast_add,Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
  rw [← Finset.sum_coe_sort]
  congr 1
  apply Finset.sum_congr rfl
  intro bb _
  let b:=bb.val
  have hb : b∈borders w := bb.prop
  let t:=previousResidue h w b i
  have hp : 0<b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
  have id : (2:ℝ)^b = 2*2^(b-1) := by rw [← pow_succ',show b-1+1=b by omega]
  rw [mul_sub,Matrix.mul_one]
  simp only [Matrix.sub_apply,Matrix.mul_apply,rewind,atom,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Q_entry]
  change _ = (if j=t then (2:ℝ)^b else 0) - (2:ℝ)^b *
      ((if j=2*t then 1/2 else 0)+(if j=2*t+1 then 1/2 else 0))
  split_ifs <;> linarith

end PatternCoin

/-! ## The two matrix series and the renewal identity -/

namespace PatternCoin
open OMA.S_mo_145887
open scoped BigOperators

lemma transfer_summable {ι : Type*} (h:ℕ) (f:ι → List Bool)
    (S:Summable (fun i=> weight (f i))) : Summable (fun i=> T h (f i)) := by
  apply Pi.summable.mpr
  intro r
  apply Pi.summable.mpr
  intro j
  apply Summable.of_nonneg_of_le _ _ S
  · intro i
    simp only [T,atom]
    split <;> simp [weight]
  · intro i
    simp only [T,atom]
    split <;> simp [weight]

noncomputable def A (h:ℕ) (w:List Bool) : Mat h := ∑' u:Av w, T h u.val
noncomputable def F (h:ℕ) (w:List Bool) : Mat h := ∑' x:Hit w, T h x.val

lemma overlap_transfer (h:ℕ) (odd:Odd (h+1)) (w:List Bool) (u:Av w) :
  T h u.val = T h (overlapEquiv w u).1.val * rewind h w (overlapEquiv w u).2.val := by
  let z:=overlapEquiv w u
  have he : u.val++w=z.1.val++w.drop z.2.val := overlap_spec w u
  have he' : u.val++w.take z.2.val=z.1.val := by
    apply List.append_cancel_right (bs:=w.drop z.2.val)
    simpa only [List.append_assoc,List.take_append_drop] using he
  change T h u.val=T h z.1.val*rewind h w z.2.val
  rw [← he',T_append,mul_assoc,prefix_rewind h odd w z.2.val
    (Finset.mem_Icc.mp (Finset.mem_filter.mp z.2.prop).1).2,mul_one]

theorem overlap_series (h:ℕ) (odd:Odd (h+1)) (w:List Bool) (hw:w≠[]) :
    A h w=F h w*(∑ b:Bor w,rewind h w b.val) := by
  let p := fun z:Hit w × Bor w => T h z.1.val * rewind h w z.2.val
  have eq (u:Av w) : T h u.val=p (overlapEquiv w u) := overlap_transfer h odd w u
  have sums : Summable p := (overlapEquiv w).summable_iff.mp (by
    change Summable (fun u=>p (overlapEquiv w u))
    simpa only [← eq] using transfer_summable h _ (av_summable w hw))
  calc
    A h w = ∑' u:Av w, p (overlapEquiv w u) := tsum_congr eq
    _ = ∑' z, p z := (overlapEquiv w).tsum_eq p
    _ = ∑' x:Hit w, ∑' b:Bor w, p (x,b) := sums.tsum_prod
    _ = F h w*(∑ b:Bor w,rewind h w b.val) := by
      simp only [tsum_fintype,p,← Finset.mul_sum]
      exact (transfer_summable h _ (hit_summable w hw)).tsum_mul_right _

lemma last_series (h:ℕ) (w:List Bool) (hw:w≠[]) :
    A h w+F h w=1+A h w*Q h := by
  let k:=fun y:Av w ⊕ Hit w=>T h (endingWord w y)
  let l:=fun z:Option (Av w × Bool)=>T h (nextWord w z)
  have ha:=transfer_summable h _ (av_summable w hw)
  have hf:=transfer_summable h _ (hit_summable w hw)
  have hs : Summable k := Summable.sum k ha hf
  have spec (z) : k (letterEquiv w hw z)=l z := congrArg (T h) (letter_spec w hw z)
  have ls : Summable l := by
    have hh:Summable (fun z=>k (letterEquiv w hw z)):=(letterEquiv w hw).summable_iff.mpr hs
    simpa only [spec] using hh
  have ss : Summable (fun p:Av w × Bool=>l (some p)) := ls.comp_injective (Option.some_injective _)
  let e:=Equiv.optionEquivSumPUnit.{0} (Av w × Bool)
  let v:=fun z => l (e.symm z)
  have hs' : Summable (v ∘ Sum.inl) := ss
  have hs'' : Summable (v ∘ Sum.inr) := (hasSum_fintype _).summable
  calc
    A h w+F h w = ∑' y, k y := (Summable.tsum_sum (f:=k) ha hf).symm
    _ = ∑' z, k (letterEquiv w hw z) := ((letterEquiv w hw).tsum_eq k).symm
    _ = ∑' z, l z := tsum_congr spec
    _ = ∑' z, v z := (e.symm.tsum_eq l).symm
    _ = (∑' z, l (some z))+l none := by
      rw [hs'.tsum_sum hs'']
      simp [v,e]
    _ = (∑' u:Av w, ∑' b:Bool, l (some (u,b)))+1 := by
      rw [ss.tsum_prod]; change _ + T h [] = _; rw [T_nil]
    _ = 1 + A h w*Q h := by
      simp only [tsum_fintype,Fintype.sum_bool,l,nextWord,T_append]
      rw [add_comm]
      congr 1
      simpa only [A,Q,← mul_add,add_comm (T h [true]) (T h [false])] using
        ha.tsum_mul_right (Q h)

theorem renewal (h:ℕ) (odd:Odd (h+1)) (w:List Bool) (hw:w≠[]) :
    F h w*(borderMatrix h w).map (Int.castRingHom ℝ)=1 := by
  rw [border_cast,mul_add,mul_one,← mul_assoc,← overlap_series h odd w hw,mul_sub,mul_one]
  have e:=last_series h w hw
  rw [← add_sub_assoc,add_comm (F h w) (A h w),e,add_sub_cancel_right]

end PatternCoin

/-! ## Regrouping terminal word masses by length -/

namespace PatternCoin
open OMA.S_mo_145887
open scoped BigOperators Fin.CommRing

abbrev Accepted (w:List Bool) (k:ℕ) := {x : Hit w // k ∣ binaryValue x.val}
abbrev Tosses (w:List Bool) (k n:ℕ) :=
  {f : Fin n → Bool // firstHit w (List.ofFn f)=true ∧ k ∣ binaryValue (List.ofFn f)}

def fromTosses (w:List Bool) (k n:ℕ) (f:Tosses w k n) :
    {x : Accepted w k // x.val.val.length=n} :=
  ⟨⟨⟨List.ofFn f.val, f.prop.1⟩, f.prop.2⟩,List.length_ofFn⟩

lemma tosses_bijective (w:List Bool) (k n:ℕ) : Function.Bijective (fromTosses w k n) := by
  constructor
  · intro f g he
    have hh := congrArg (fun z : {x : Accepted w k // x.val.val.length=n}=>z.val.val.val) he
    exact Subtype.ext (List.ofFn_injective hh)
  · rintro ⟨⟨⟨xs,hit⟩,dvd⟩,len⟩
    change xs.length=n at len
    subst n
    have he: List.ofFn xs.get=xs := List.ofFn_get xs
    exact ⟨⟨xs.get,by simpa only [he] using And.intro hit dvd⟩,Subtype.ext (Subtype.ext (Subtype.ext he))⟩

lemma first_mass_sum (w:List Bool) (hw:w≠[]) (k:ℕ) :
  HasSum (firstHitMass w k) (∑' x:Accepted w k, weight x.val.val) := by
  classical
  have hs : Summable (fun x:Accepted w k=>weight x.val.val) := (hit_summable w hw).subtype _
  have hf := hs.hasSum.tsum_fiberwise (fun x:Accepted w k=>x.val.val.length)
  apply hf.congr_fun
  intro n
  let e:=Equiv.ofBijective (fromTosses w k n) (tosses_bijective w k n)
  symm
  change (∑' x:{x:Accepted w k//x.val.val.length=n}, weight x.val.val.val)=firstHitMass w k n
  rw [← e.tsum_eq (fun x=>weight x.val.val.val)]
  have hwt (f:Tosses w k n): weight (e f).val.val.val=(1/2:ℝ)^n := by
    change (1/2:ℝ)^(List.ofFn f.val).length=_
    rw [List.length_ofFn]
  simp only [hwt,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_subtype]
  simp [firstHitMass,div_eq_mul_inv]

theorem terminal_entry (h:ℕ) (w:List Bool) (hw:w≠[]) :
    HasSum (firstHitMass w (h+1)) (F h w 0 0) := by
  classical
  have ss:=transfer_summable h _ (hit_summable w hw)
  have et := Pi.hasSum.mp (Pi.hasSum.mp ss.hasSum (0:Fin (h+1))) (0:Fin (h+1))
  have elem (x:Hit w) : T h x.val 0 0 =
    Set.indicator {x:Hit w|(h+1) ∣ binaryValue x.val} (fun x=>weight x.val) x := by
    simp [T,atom,advance,Set.indicator,eq_comm (a:=(0:Fin (h+1))),Fin.natCast_eq_zero]
  have entry : F h w 0 0=∑' x:Accepted w (h+1), weight x.val.val := by
    calc
      F h w 0 0=∑' x:Hit w, T h x.val 0 0 := et.tsum_eq.symm
      _ = _ := (tsum_congr elem).trans (tsum_subtype _ _).symm
  rw [entry]
  exact first_mass_sum w hw (h+1)

end PatternCoin

/-! ## The zero-residue cofactor -/

namespace PatternCoin
open OMA.S_mo_145887
open scoped BigOperators

theorem cofactor_zero (h:ℕ) (D : Matrix (Fin (h+1)) (Fin (h+1)) ℤ) (G:Mat h)
    (hi : G * D.map (Int.castRingHom ℝ) = 1) :
    D.det ≠ 0 ∧ G 0 0 = (((D.submatrix Fin.succ Fin.succ).det : ℚ) / D.det : ℚ) := by
  let M : Mat h := D.map (Int.castRingHom ℝ)
  have he : G * M = 1 := hi
  have hd : G.det * M.det=1 := by simpa only [Matrix.det_mul,Matrix.det_one] using congrArg Matrix.det he
  have nz : M.det≠0 := fun hz=>by rw [hz,mul_zero] at hd; exact zero_ne_one hd
  have castD : M.det=(D.det:ℝ) := (Int.cast_det D).symm
  have castM : (M.submatrix Fin.succ Fin.succ).det=((D.submatrix Fin.succ Fin.succ).det:ℝ) :=
    (Int.cast_det (D.submatrix Fin.succ Fin.succ)).symm
  refine ⟨fun hz=> nz (by rw [castD,hz,Int.cast_zero]),?_⟩
  have hc : M.det • G=M.adjugate := by
    calc
      _ = G*(M*M.adjugate) := by rw [Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
      _ = _ := by rw [← mul_assoc,he,one_mul]
  have entry:=congrArg (fun X : Mat h=> X 0 0) hc
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_fin_succ_eq_det_submatrix,
    Fin.val_zero,zero_add,pow_zero,one_mul] at entry
  simp only [Rat.cast_div,Rat.cast_intCast]
  rw [← castD,← castM,eq_div_iff nz,mul_comm]
  exact entry

end PatternCoin

theorem OMA.solution : type_of% @OMA.S_mo_145887.main := by
  apply PatternCoin.even_reduction
  intro w h hw ho
  obtain ⟨nz, prob⟩ := PatternCoin.cofactor_zero h _ _ (PatternCoin.renewal h ho w hw)
  exact ⟨nz, prob ▸ PatternCoin.terminal_entry h w hw⟩
