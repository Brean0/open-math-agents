import OMAReductions.R_arxiv_1909_07141_R1_H1_R1_H1_R1

/-!
# Assembling the cyclic three-color allocation
Credit: @Brean0

The increasing enumeration of the beads of a given color identifies its cyclic
gap classes. After assigning the primary segment, enumerate the remaining beads
of the other two colors. Averaging fixed-length cyclic segments of this binary
word gives enough beads of one color and leaves enough of the other. Lifting
both segments to the original word takes at most four internal cuts.
-/

namespace CakeRank

/-- Counting marked beads before the j-th marked position recovers its zero-based index. -/
theorem rank_embed {L N : ℕ} (S : Finset (Fin L)) (hS : S.card=N) (j : Fin N) :
    (S.filter fun x => x < S.orderEmbOfFin hS j).card = j.val := by
  let e := S.orderEmbOfFin hS
  have hset : (S.filter fun x => x < e j) = (Finset.Iio j).map e.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨hx,hlt⟩
      obtain ⟨k,rfl⟩ := (show x ∈ Set.range e by simpa [e, Finset.range_orderEmbOfFin] using hx)
      exact ⟨k,e.lt_iff_lt.mp hlt,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨S.orderEmbOfFin_mem hS k,e.strictMono hk⟩
  change (S.filter fun x => x < e j).card = j.val
  rw [hset,Finset.card_map,Fin.card_Iio]

/-- The j-th marked bead precedes a position exactly when that position has at least j+1
marked predecessors. This also applies to unmarked positions. -/
theorem embed_lt_iff_rank {L N : ℕ} (S : Finset (Fin L)) (hS : S.card=N)
    (j : Fin N) (x : Fin L) :
    S.orderEmbOfFin hS j < x ↔ j.val < (S.filter fun y => y<x).card := by
  let e := S.orderEmbOfFin hS
  have eq := rank_embed S hS j
  change (S.filter fun y => y < e j).card = j.val at eq
  change e j < x ↔ _
  constructor
  · intro h
    have sub : insert (e j) (S.filter fun y => y<e j) ⊆ S.filter fun y => y<x := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact Finset.mem_filter.mpr ⟨S.orderEmbOfFin_mem hS j,h⟩
      · obtain ⟨hs,hl⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨hs,hl.trans h⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp),eq] at le
    omega
  · intro h
    by_contra! bad
    have sub : (S.filter fun y => y<x) ⊆ S.filter fun y => y<e j := by
      intro t ht
      obtain ⟨hs,hl⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hs,hl.trans_le bad⟩
    exact h.not_ge (eq ▸ Finset.card_le_card sub)

end CakeRank


namespace CakeCircle

private lemma one_wrap {N m : ℕ} (h : m < 2*N) :
    m%N = if m<N then m else m-N := by
  split_ifs with hn
  · exact Nat.mod_eq_of_lt hn
  rw [Nat.mod_eq_sub_mod (by omega : N ≤ m),Nat.mod_eq_of_lt (by omega)]

/-- An inclusive cyclic segment of k marked points beginning at index r. -/
lemma marked_arc {N k r t : ℕ} (hr : r<N) (ht : t<N) (hk : 0<k) (hkN : k≤N) :
    let e := (r+(k-1))%N
    ((r≤e ∧ r≤t ∧ t≤e) ∨ (e<r ∧ (r≤t ∨ t≤e))) ↔
      ∃ j<k, t=(r+j)%N := by
  dsimp only
  rw [one_wrap (by omega : r+(k-1) < 2*N)]
  split_ifs with h
  · constructor
    · intro H
      exact ⟨t-r,by omega,by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
    · rintro ⟨j,hj,hh⟩
      rw [Nat.mod_eq_of_lt (by omega)] at hh
      omega
  · constructor
    · intro H
      by_cases hrt : r≤t
      · exact ⟨t-r,by omega,by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
      · exact ⟨N+t-r,by omega,by rw [one_wrap (by omega),if_neg (by omega)]; omega⟩
    · rintro ⟨j,hj,hh⟩
      rw [one_wrap (by omega)] at hh
      split_ifs at hh <;> omega

/-- An unmarked bead with c preceding marked beads lies in the shortest such interval
exactly when its gap is one of the k-1 internal gaps. c=N and c=0 share the wraparound gap. -/
lemma foreign_arc {N k r c : ℕ} (hr : r<N) (hc : c≤N) (hk : 0<k) (hkN : k≤N) :
    let e := (r+(k-1))%N
    ((r≤e ∧ r<c ∧ c≤e) ∨ (e<r ∧ (r<c ∨ c≤e))) ↔
      ∃ j<k-1, c%N=(r+1+j)%N := by
  dsimp only
  rw [one_wrap (by omega : r+(k-1)<2*N),one_wrap (by omega : c<2*N)]
  split_ifs with h hl
  · constructor
    · intro H
      exact ⟨c-r-1,by omega,by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
    · rintro ⟨j,hj,hh⟩
      rw [Nat.mod_eq_of_lt (by omega)] at hh
      omega
  · constructor
    · omega
    · rintro ⟨j,hj,hh⟩
      rw [Nat.mod_eq_of_lt (by omega)] at hh
      omega
  · constructor
    · intro H
      by_cases hrc : r<c
      · exact ⟨c-r-1,by omega,by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
      · exact ⟨N+c-r-1,by omega,by rw [one_wrap (by omega),if_neg (by omega)]; omega⟩
    · rintro ⟨j,hj,hh⟩
      rw [one_wrap (by omega)] at hh
      split_ifs at hh <;> omega
  · constructor
    · intro H
      exact ⟨N-r-1,by omega,by rw [one_wrap (by omega),if_neg (by omega)]; omega⟩
    · rintro ⟨j,hj,hh⟩
      omega

end CakeCircle


namespace CakeArc

/-- Inclusive segment in the standard circular order on the bead positions. -/
def segment {L : ℕ} (p q : Fin L) : Finset (Fin L) := Finset.univ.filter fun h =>
  (p ≤ q ∧ p ≤ h ∧ h ≤ q) ∨ (q < p ∧ (p ≤ h ∨ h ≤ q))

/-- A segment of marked positions and its lift to the original circle have exactly
the same marked members. -/
theorem marked_mem {L N k : ℕ} [NeZero N] (S : Finset (Fin L)) (hS : S.card=N)
    (r t : Fin N) (hk : 0<k) (hkN : k≤N) :
    let e := S.orderEmbOfFin hS
    let last := Fin.ofNat N (r.val+(k-1))
    e t ∈ segment (e r) (e last) ↔ ∃ j<k, t=r+Fin.ofNat N j := by
  dsimp only
  simp only [segment,Finset.mem_filter,Finset.mem_univ,true_and,
    OrderEmbedding.le_iff_le,OrderEmbedding.lt_iff_lt,Fin.ext_iff]
  have h := CakeCircle.marked_arc (r := r.val) (t := t.val) r.isLt t.isLt hk hkN
  refine h.trans (exists_congr fun j => and_congr_right fun _ => ?_)
  simp [Fin.add_def, Nat.add_mod_mod]

/-- Foreign membership is exactly the cyclic gap label used by the step statement. -/
theorem foreign_mem {L N k : ℕ} [NeZero N] (S : Finset (Fin L)) (hS : S.card=N)
    (r : Fin N) (x : Fin L) (hx : x∉S) (hk : 0<k) (hkN : k≤N) :
    let e := S.orderEmbOfFin hS
    let last := Fin.ofNat N (r.val+(k-1))
    x ∈ segment (e r) (e last) ↔ ∃ j<k-1,
      Fin.ofNat N ((S.filter fun h => h<x).card) = (r+1)+Fin.ofNat N j := by
  let e := S.orderEmbOfFin hS
  let v := Fin.ofNat N (r.val+(k-1))
  let c := (S.filter fun h => h<x).card
  have hc : c≤N := hS ▸ Finset.card_filter_le _ _
  have low (t : Fin N) : e t ≤ x ↔ t.val < c := by
    have hn : e t ≠ x := fun eq => hx (eq ▸ S.orderEmbOfFin_mem hS t)
    exact (show e t ≤ x ↔ e t < x from ⟨fun h => lt_of_le_of_ne h hn,le_of_lt⟩).trans (CakeRank.embed_lt_iff_rank S hS t x)
  have high (t : Fin N) : x ≤ e t ↔ c ≤ t.val :=
    (not_lt.symm.trans (not_congr (CakeRank.embed_lt_iff_rank S hS t x))).trans not_lt
  change x ∈ segment (e r) (e v) ↔ _
  simp only [segment,Finset.mem_filter,Finset.mem_univ,true_and,OrderEmbedding.le_iff_le,
    OrderEmbedding.lt_iff_lt, low, high,Fin.ext_iff]
  have h := CakeCircle.foreign_arc (r := r.val) r.isLt hc hk hkN
  refine h.trans (exists_congr fun j => and_congr_right fun _ => ?_)
  simp [Fin.add_def, Nat.add_mod_mod, Nat.mod_add_mod, c]

end CakeArc

namespace CakeArc

lemma injective_shifts {N k : ℕ} [NeZero N] (r : Fin N) (hk : k≤N) :
    Set.InjOn (fun j : ℕ => r+Fin.ofNat N j) (Finset.range k : Set ℕ) := by
  rintro i hi j hj he
  have h := congrArg Fin.val (add_left_cancel he)
  change i%N=j%N at h
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hk),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)] at h
  exact h

/-- Count marked members of any color or predicate in a lifted arc. -/
theorem marked_count {L N k : ℕ} [NeZero N] (S : Finset (Fin L)) (hS : S.card=N)
    (r : Fin N) (hk : 0<k) (hkN : k≤N) (P : Fin L → Prop) [DecidablePred P] :
    let e := S.orderEmbOfFin hS
    let last := Fin.ofNat N (r.val+(k-1))
    (S.filter fun x => x∈segment (e r) (e last) ∧ P x).card =
      ∑ j ∈ Finset.range k, if P (e (r+Fin.ofNat N j)) then 1 else 0 := by
  classical
  let e := S.orderEmbOfFin hS
  let v := Fin.ofNat N (r.val+(k-1))
  let B := (Finset.range k).filter fun j => P (e (r+Fin.ofNat N j))
  have he : S.filter (fun x => x∈segment (e r) (e v) ∧ P x) =
      B.image (fun j => e (r+Fin.ofNat N j)) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_image,B,Finset.mem_range]
    constructor
    · rintro ⟨hx,hw,hp⟩
      obtain ⟨t,rfl⟩ := (show x ∈ Set.range e by simpa [e, Finset.range_orderEmbOfFin] using hx)
      obtain ⟨j,hj,ht⟩ := (marked_mem S hS r t hk hkN).mp hw
      exact ⟨j, ⟨hj,ht ▸ hp⟩, congrArg e ht.symm⟩
    · rintro ⟨j,⟨hj,hp⟩,rfl⟩
      exact ⟨S.orderEmbOfFin_mem hS _, (marked_mem S hS r _ hk hkN).mpr ⟨j,hj,rfl⟩,hp⟩
  have hinj : (B : Set ℕ).InjOn (fun j => e (r+Fin.ofNat N j)) := by
    intro i hi j hj eq
    exact injective_shifts r hkN (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 (e.injective eq)
  change (S.filter fun x => x∈segment (e r) (e v) ∧ P x).card = _
  rw [he,Finset.card_image_iff.mpr hinj]
  simp only [B,Finset.sum_boole]
  rfl

/-- Count unmarked beads of a second color in terms of the known gap array. -/
theorem foreign_count {L N k : ℕ} [NeZero N] (S T : Finset (Fin L)) (hS : S.card=N)
    (hd : Disjoint S T) (r : Fin N) (hk : 0<k) (hkN : k≤N) :
    let e := S.orderEmbOfFin hS
    let last := Fin.ofNat N (r.val+(k-1))
    let rank := fun x => Fin.ofNat N ((S.filter fun h => h<x).card)
    (T.filter fun x => x∈segment (e r) (e last)).card =
      ∑ j ∈ Finset.range (k-1), (T.filter fun h => rank h = (r+1)+Fin.ofNat N j).card := by
  classical
  dsimp only
  let rank x := Fin.ofNat N ((S.filter fun h => h<x).card)
  let I := (Finset.range (k-1)).image fun j => (r+1)+Fin.ofNat N j
  have he := Finset.sum_card_fiberwise_eq_card_filter T I rank
  rw [Finset.sum_image (injective_shifts (r+1) (by omega : k-1≤N))] at he
  refine Eq.trans ?_ he.symm
  congr 1
  apply Finset.filter_congr
  intro x hx
  have hn : x∉S := fun h => Finset.disjoint_left.mp hd h hx
  have hm := foreign_mem S hS r x hn hk hkN
  dsimp only at hm
  rw [hm]
  simp only [I,Finset.mem_image,Finset.mem_range,rank]
  exact exists_congr fun j => and_congr_right fun _ => eq_comm

end CakeArc


namespace CakeResidual

/-- On a binary circular word, one cyclic interval meets the first quota and
leaves the second quota to its complement, with unequal bead populations. -/
theorem binary_circle {U V b c : ℕ} [NeZero (U+V)] (f : Fin (U+V) → Bool)
    (hU : ∑ s, (if f s then 1 else 0 : ℕ) = U)
    (hV : c ≤ V) (hb : b ≤ U) (hbudget : b*V + c*U ≤ U*V) :
    ∃ s : Fin (U+V),
      b ≤ ∑ j ∈ Finset.range (b+(V-c)), (if f (s+Fin.ofNat (U+V) j) then 1 else 0 : ℕ) ∧
      (∑ j ∈ Finset.range (b+(V-c)), (if f (s+Fin.ofNat (U+V) j) then 0 else 1 : ℕ)) ≤ V-c ∧
      b+(V-c) ≤ U+V := by
  let K := b+(V-c)
  let count (s : Fin (U+V)) := ∑ j ∈ Finset.range K, (if f (s+Fin.ofNat (U+V) j) then 1 else 0 : ℕ)
  have avg : ∑ s, count s = K*U := by
    unfold count
    rw [Finset.sum_comm]
    have shift (j : ℕ) : ∑ s : Fin (U+V), (if f (s+Fin.ofNat (U+V) j) then 1 else 0 : ℕ) = U := by
      exact (Equiv.sum_comp (Equiv.addRight (Fin.ofNat (U+V) j)) (fun t => (if f t then 1 else 0 : ℕ))).trans hU
    calc
      _ = ∑ _j ∈ Finset.range K, U := Finset.sum_congr rfl (fun j _ => shift j)
      _ = _ := by simp
  have budget : (U+V)*b ≤ K*U := by
    have fix : V-c+c=V := by omega
    dsimp only [K]
    nlinarith [congrArg (U*·) fix]
  obtain ⟨s, hs⟩ : ∃ s, b ≤ count s := by
    by_contra! fail
    have lt : (∑ s, count s) < ∑ _ : Fin (U+V), b :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => fail i)
    exact (not_lt_of_ge budget) (by simpa [avg] using lt)
  refine ⟨s, hs, ?_, by omega⟩
  have both : count s + (∑ j ∈ Finset.range K, (if f (s+Fin.ofNat (U+V) j) then 0 else 1 : ℕ)) = K := by
    unfold count
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _j ∈ Finset.range K, (1 : ℕ) := Finset.sum_congr rfl (fun j _ => by
        cases f (s+Fin.ofNat (U+V) j) <;> simp)
      _ = _ := by simp
  change (∑ j ∈ Finset.range K, (if f (s+Fin.ofNat (U+V) j) then 0 else 1 : ℕ)) ≤ V-c
  have hK : K = b+(V-c) := rfl
  omega

end CakeResidual


namespace CakeResidual

/-- Lifting the binary choice through the increasing enumeration preserves both colors. -/
theorem choose_segment {L b c : ℕ} (B C : Finset (Fin L)) (hd : Disjoint B C)
    (hpos : 0<b) (hb : b≤B.card) (hc : c≤C.card)
    (hbudget : b*C.card+c*B.card≤B.card*C.card) :
    ∃ p q : Fin L, b ≤ (B.filter fun x => x ∈ CakeArc.segment p q).card ∧
      c ≤ (C.filter fun x => x ∉ CakeArc.segment p q).card := by
  classical
  let S := B∪C
  let N := B.card+C.card
  have hS : S.card = N := Finset.card_union_of_disjoint hd
  have : NeZero (B.card+C.card) := ⟨by omega⟩
  let e := S.orderEmbOfFin hS
  let f := fun j => decide (e j ∈ B)
  have hfull : (Finset.univ.filter fun j => e j∈B).map e.toEmbedding = B := by
    ext x
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩; exact hj
    · intro hx
      have hxS : x∈S := Finset.mem_union_left C hx
      obtain ⟨j,rfl⟩ := (show x∈Set.range e by simpa [e,Finset.range_orderEmbOfFin] using hxS)
      exact ⟨j,hx,rfl⟩
  have hf : (∑ j, (if f j then 1 else 0 : ℕ)) = B.card := by
    rw [← hfull, Finset.card_map]
    simp only [f, decide_eq_true_eq, Finset.sum_boole]
    rfl
  obtain ⟨t,ht,ht',hk⟩ := binary_circle f hf hc hb hbudget
  let K := b+(C.card-c)
  have hK : 0<K := by dsimp [K]; omega
  let p := e t
  let q := e (Fin.ofNat N (t.val+(K-1)))
  let R := CakeArc.segment p q
  refine ⟨p,q,?_,?_⟩
  · have hm := CakeArc.marked_count S hS t hK hk (fun x => x∈B)
    change (S.filter fun x => x∈R ∧ x∈B).card = _ at hm
    have he : S.filter (fun x => x∈R ∧ x∈B) = B.filter (fun x => x∈R) := by
      ext x
      simp [S]
      tauto
    rw [he] at hm
    change b ≤ (B.filter fun x => x∈R).card
    rw [hm]
    simpa only [f,decide_eq_true_eq] using ht
  · have hm := CakeArc.marked_count S hS t hK hk (fun x => x∉B)
    change (S.filter fun x => x∈R ∧ x∉B).card = _ at hm
    have he : S.filter (fun x => x∈R ∧ x∉B) = C.filter (fun x => x∈R) := by
      ext x
      have hdis : x∈C → x∉B := fun hx hb' => Finset.disjoint_left.mp hd hb' hx
      simp [S]
      tauto
    rw [he] at hm
    have hbound : (C.filter fun x => x∈R).card ≤ C.card-c := by
      rw [hm]
      simpa only [f,decide_eq_true_eq,ite_not] using ht'
    have hp := Finset.card_filter_add_card_filter_not (s := C) (fun x => x∈R)
    change c ≤ (C.filter fun x => x∉R).card
    omega

end CakeResidual


namespace CakeCuts

/-- Subtracting the two prefix counts gives exactly the beads in a half-open interval. -/
lemma count_interval {L : ℕ} (w : Fin L → Fin 3) (i : Fin 3)
    (p q : Fin (L+1)) (hpq : p ≤ q) :
    (Finset.univ.filter fun h : Fin L => h.val < q.val ∧ w h=i).card -
      (Finset.univ.filter fun h : Fin L => h.val < p.val ∧ w h=i).card =
    (Finset.univ.filter fun h : Fin L => p.val ≤ h.val ∧ h.val < q.val ∧ w h=i).card := by
  let P := Finset.univ.filter fun h : Fin L => h.val < p.val ∧ w h=i
  let Q := Finset.univ.filter fun h : Fin L => h.val < q.val ∧ w h=i
  have hsub : P ⊆ Q := by
    intro h hh
    obtain ⟨hl,hw⟩ := (Finset.mem_filter.mp hh).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hl.trans_le hpq), hw⟩
  have he : Q \ P = Finset.univ.filter fun h : Fin L => p.val ≤ h.val ∧ h.val < q.val ∧ w h=i := by
    ext h
    simp [P,Q]
    omega
  rw [← he]
  exact (Finset.card_sdiff_of_subset hsub).symm

/-- Every position of a word lies between two successive cuts, including cuts that coincide. -/
lemma containing_slot {L : ℕ} (q : Fin 6 → Fin (L+1)) (hzero : q 0=0)
    (hend : q (Fin.last 5)=Fin.last L) (x : Fin L) :
    ∃ j : Fin 5, (q j.castSucc).val ≤ x.val ∧ x.val < (q j.succ).val := by
  have h0 : (q 0).val ≤ x.val := by simp [hzero]
  have h5 : x.val < (q 5).val := by change x.val < (q (Fin.last 5)).val; rw [hend]; exact x.isLt
  by_cases h1 : x.val < (q 1).val
  · exact ⟨0,h0,h1⟩
  by_cases h2 : x.val < (q 2).val
  · exact ⟨1,by simpa using le_of_not_gt h1,h2⟩
  by_cases h3 : x.val < (q 3).val
  · exact ⟨2,by simpa using le_of_not_gt h2,h3⟩
  by_cases h4 : x.val < (q 4).val
  · exact ⟨3,by simpa using le_of_not_gt h3,h4⟩
  exact ⟨4,by simpa using le_of_not_gt h4,h5⟩

/-- Count the allocations from a constant owner on each of five consecutive pieces. -/
theorem assigned_count {L : ℕ} (w owner : Fin L → Fin 3)
    (q : Fin 6 → Fin (L+1)) (hm : Monotone q) (hzero : q 0=0)
    (hend : q (Fin.last 5)=Fin.last L) (o : Fin 5 → Fin 3)
    (howner : ∀ (j : Fin 5) (x : Fin L), (q j.castSucc).val ≤ x.val →
      x.val < (q j.succ).val → owner x=o j) (i : Fin 3) :
    (Finset.univ.filter fun x : Fin L => w x=i ∧ owner x=i).card =
      ∑ j : Fin 5, if o j=i then
        (Finset.univ.filter fun h : Fin L => h.val < (q j.succ).val ∧ w h=i).card -
        (Finset.univ.filter fun h : Fin L => h.val < (q j.castSucc).val ∧ w h=i).card else 0 := by
  classical
  choose slot below above using containing_slot q hzero hend
  have slot_iff (x : Fin L) (j : Fin 5) : slot x = j ↔
      (q j.castSucc).val ≤ x.val ∧ x.val < (q j.succ).val := by
    constructor
    · rintro rfl
      exact ⟨below x,above x⟩
    · rintro ⟨lo,hi⟩
      rcases lt_trichotomy (slot x) j with hl|he|hr
      · have hcut : (slot x).succ ≤ j.castSucc := by exact hl
        exact False.elim ((above x).not_ge ((show (q (slot x).succ).val ≤ (q j.castSucc).val from hm hcut).trans lo))
      · exact he
      · have hcut : j.succ ≤ (slot x).castSucc := by exact hr
        exact False.elim (hi.not_ge ((show (q j.succ).val ≤ (q (slot x).castSucc).val from hm hcut).trans (below x)))
  let assigned := Finset.univ.filter fun x : Fin L => w x=i ∧ owner x=i
  have split := Finset.card_eq_sum_card_fiberwise (f := slot) (s := assigned) (t := Finset.univ) (by simp)
  refine split.trans (Finset.sum_congr rfl ?_)
  intro j _
  by_cases bo : o j=i
  · rw [if_pos bo,count_interval w i _ _ (hm (Fin.castSucc_le_succ _))]
    congr 1
    ext x
    simp only [assigned,Finset.mem_filter,Finset.mem_univ,true_and,slot_iff]
    constructor
    · rintro ⟨⟨hw,_⟩,lo,hi⟩
      exact ⟨lo,hi,hw⟩
    · rintro ⟨lo,hi,hw⟩
      exact ⟨⟨hw,(howner j x lo hi).trans bo⟩,lo,hi⟩
  · rw [if_neg bo, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [assigned,Finset.mem_filter,Finset.mem_univ,true_and,slot_iff] at hx
    exact bo ((howner j x hx.2.1 hx.2.2).symm.trans hx.1.2)


/-- At most four interior breakpoints suffice for the exact cut format of the problem. -/
theorem four_breakpoints {L : ℕ} (w owner : Fin L → Fin 3) (a : Fin 3 → ℕ)
    (D : Finset (Fin (L+1))) (h0 : 0∈D) (hL : Fin.last L∈D) (hsize : D.card ≤ 6)
    (sep : ∀ x y : Fin L, (∀ t ∈ D, (x.val<t.val ↔ y.val<t.val)) → owner x=owner y)
    (hquota : ∀ i, a i ≤ (Finset.univ.filter fun x : Fin L => w x=i ∧ owner x=i).card) :
    ∃ (q : Fin 6 → Fin (L+1)) (o : Fin 5 → Fin 3),
      Monotone q ∧ q 0=0 ∧ q (Fin.last 5)=Fin.last L ∧
      ∀ i, a i ≤ ∑ j, if o j=i then
        (Finset.univ.filter fun h : Fin L => h.val < (q j.succ).val ∧ w h=i).card -
        (Finset.univ.filter fun h : Fin L => h.val < (q j.castSucc).val ∧ w h=i).card else 0 := by
  classical
  have dpos := Finset.card_pos.mpr (show D.Nonempty from ⟨0,h0⟩)
  let idx (j : Fin 6) : Fin D.card := ⟨min j.val (D.card-1),by omega⟩
  let e := D.orderIsoOfFin (rfl : D.card=D.card)
  let q (j : Fin 6) : Fin (L+1) := (e (idx j)).1
  have hm : Monotone q := by
    intro z y h
    apply e.monotone
    change min z.val (D.card-1) ≤ min y.val (D.card-1)
    exact min_le_min_right _ h
  have covers (t : Fin (L+1)) (ht : t ∈ D) : ∃ k : Fin 6, q k=t := by
    let i := e.symm ⟨t,ht⟩
    let k : Fin 6 := ⟨i.val, by omega⟩
    have f : idx k=i := by apply Fin.ext; change min i.val (D.card-1)=i.val; omega
    refine ⟨k,?_⟩
    simp [q,f,i]
  obtain ⟨first,first_eq⟩ := covers 0 h0
  obtain ⟨last,last_eq⟩ := covers (Fin.last L) hL
  have q0 : q 0=0 := le_antisymm (first_eq ▸ hm (show 0≤first from Fin.zero_le _)) (Fin.zero_le _)
  have qL : q (Fin.last 5)=Fin.last L :=
    le_antisymm (Fin.le_last _) (last_eq ▸ hm (Fin.le_last last))
  let inSlot (j : Fin 5) (x : Fin L) := (q j.castSucc).val ≤ x.val ∧ x.val < (q j.succ).val
  let o (j : Fin 5) : Fin 3 := if h : ∃ x, inSlot j x then owner h.choose else 0
  have constOn (j : Fin 5) (x : Fin L) (lo : (q j.castSucc).val ≤ x.val) (hi : x.val < (q j.succ).val) :
      owner x=o j := by
    have found : ∃ x, inSlot j x := ⟨x,lo,hi⟩
    rw [show o j=owner found.choose by simp [o,found]]
    apply sep
    intro t ht
    obtain ⟨k,rfl⟩ := covers t ht
    obtain ⟨ly,uy⟩ := found.choose_spec
    by_cases hkj : k≤j.castSucc
    · have below : (q k).val ≤ (q j.castSucc).val := hm hkj
      omega
    · have after : j.succ ≤ k := by
        have := lt_of_not_ge hkj
        exact this
      have above : (q j.succ).val ≤ (q k).val := hm after
      omega
  exact ⟨q,o,hm,q0,qL,fun i => (hquota i).trans_eq (assigned_count w owner q hm q0 qL o constOn i)⟩

end CakeCuts


namespace CakeGlue

/-- A second raw cyclic segment, with the primary one taking priority in their overlap,
costs at most four cuts. The two segments may wrap around the word independently. -/
theorem two_segments {L : ℕ} (w : Fin L → Fin 3) (a : Fin 3 → ℕ)
    (p q r s : Fin L) (u v z : Fin 3)
    (hquota : ∀ i, a i ≤ (Finset.univ.filter fun x => w x=i ∧
      (if x∈CakeArc.segment p q then u else if x∈CakeArc.segment r s then v else z)=i).card) :
    ∃ (Q : Fin 6 → Fin (L+1)) (o : Fin 5 → Fin 3),
      Monotone Q ∧ Q 0=0 ∧ Q (Fin.last 5)=Fin.last L ∧
      ∀ i, a i ≤ ∑ j, if o j=i then
        (Finset.univ.filter fun h : Fin L => h.val < (Q j.succ).val ∧ w h=i).card -
        (Finset.univ.filter fun h : Fin L => h.val < (Q j.castSucc).val ∧ w h=i).card else 0 := by
  classical
  let D : Finset (Fin (L+1)) := {0,Fin.last L,p.castSucc,q.succ,r.castSucc,s.succ}
  let owner (x : Fin L) : Fin 3 := if x∈CakeArc.segment p q then u else if x∈CakeArc.segment r s then v else z
  apply CakeCuts.four_breakpoints w owner a D (by simp [D]) (by simp [D]) _ _ hquota
  · dsimp only [D]
    apply le_trans (Finset.card_insert_le ..)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le ..)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le ..)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le ..)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le ..)
    simp
  · intro x y eq
    have same (l h : Fin L) (hl : l.castSucc∈D) (hh : h.succ∈D) :
        x∈CakeArc.segment l h ↔ y∈CakeArc.segment l h := by
      have lo := eq _ hl
      have hi := eq _ hh
      change (x.val < l.val ↔ y.val < l.val) at lo
      change (x.val < h.val+1 ↔ y.val < h.val+1) at hi
      simp only [CakeArc.segment,Finset.mem_filter,Finset.mem_univ,true_and,
        Fin.le_def,Fin.lt_def]
      omega
    simp [owner,same p q (by simp [D]) (by simp [D]), same r s (by simp [D]) (by simp [D])]

end CakeGlue


namespace CakeAllocation

def color {L : ℕ} (w : Fin L → Fin 3) (i : Fin 3) := Finset.univ.filter fun h => w h=i

def outside {L : ℕ} (w : Fin L → Fin 3) (i : Fin 3) (P : Finset (Fin L)) :=
  (color w i).filter fun h => h∉P

def inside {L : ℕ} (w : Fin L → Fin 3) (i : Fin 3) (P : Finset (Fin L)) :=
  (color w i).filter fun h => h∈P

def Solved {L : ℕ} (w : Fin L → Fin 3) (a : Fin 3 → ℕ) : Prop :=
  ∃ (Q : Fin 6 → Fin (L+1)) (o : Fin 5 → Fin 3),
    Monotone Q ∧ Q 0=0 ∧ Q (Fin.last 5)=Fin.last L ∧
    ∀ i, a i ≤ ∑ j, if o j=i then
      (Finset.univ.filter fun h : Fin L => h.val < (Q j.succ).val ∧ w h=i).card -
      (Finset.univ.filter fun h : Fin L => h.val < (Q j.castSucc).val ∧ w h=i).card else 0

lemma three (u v z i:Fin 3) (huv:u≠v) (huz:u≠z) (hvz:v≠z) : i=u ∨ i=v ∨ i=z := by
  decide +revert

theorem allocate {L : ℕ} (w : Fin L → Fin 3) (a : Fin 3 → ℕ) (p q : Fin L)
    (u v z : Fin 3) (huv:u≠v) (huz:u≠z) (hvz:v≠z) :
    let P := CakeArc.segment p q
    let B := outside w v P
    let C := outside w z P
    a u ≤ (inside w u P).card → a v ≤ B.card → a z ≤ C.card →
      a v*C.card + a z*B.card ≤ B.card*C.card → Solved w a := by
  classical
  let P := CakeArc.segment p q
  let B := outside w v P
  let C := outside w z P
  dsimp only
  intro hu hv hz budget
  have hd : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro t ht hs
    have h1 : w t=v := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    have h2 : w t=z := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
    exact hvz (h1.symm.trans h2)
  obtain ⟨r,s,hrv,hrz⟩ : ∃ r s : Fin L,
      a v ≤ (B.filter fun x => x∈CakeArc.segment r s).card ∧
      a z ≤ (C.filter fun x => x∉CakeArc.segment r s).card := by
    by_cases h : 0<a v
    · exact CakeResidual.choose_segment B C hd h hv hz budget
    · refine ⟨p,q,by omega,?_⟩
      have he : C.filter (fun x => x∉P) = C := by
        ext x
        simp [C,outside]
      change a z ≤ (C.filter fun x => x∉P).card
      rwa [he]
  let R := CakeArc.segment r s
  apply CakeGlue.two_segments w a p q r s u v z
  intro i
  rcases three u v z i huv huz hvz with hi|hi|hi <;> subst i
  · refine le_trans hu (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨hw,hp⟩ : w x=u ∧ x∈P := by simpa [inside,color] using hx
    simpa [P,R] using (show w x=u ∧ (if x∈P then u else if x∈R then v else z)=u by simp [hw,hp])
  · refine le_trans hrv (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨⟨hw,hp⟩,hr⟩ : (w x=v ∧ x∉P) ∧ x∈R := by simpa [B,outside,color,R] using hx
    simpa [P,R] using (show w x=v ∧ (if x∈P then u else if x∈R then v else z)=v by simp [hw,hp,hr])
  · refine le_trans hrz (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨⟨hw,hp⟩,hr⟩ : (w x=z ∧ x∉P) ∧ x∉R := by simpa [C,outside,color,R] using hx
    simpa [P,R] using (show w x=z ∧ (if x∈P then u else if x∈R then v else z)=z by simp [hw,hp,hr])

lemma common_budget {b c U V : ℕ} (hu:b+c≤U) (hv:b+c≤V) : b*V+c*U≤U*V := by
  rcases le_total U V with h|h
  · calc
      _ ≤ b*V+c*V := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
      _ = (b+c)*V := (Nat.add_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hu
  · calc
      _ ≤ b*U+c*U := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
      _ = (b+c)*U := (Nat.add_mul ..).symm
      _ ≤ V*U := Nat.mul_le_mul_right _ hv
      _ = _ := Nat.mul_comm .. 

end CakeAllocation


namespace CakeAllocation

theorem glue_primary : OMA.R_arxiv_1909_07141_R1_H1_R1_H1_R1.H2 := by
  classical
  intro N L inst w
  dsimp only
  intro balanced a hasum u v z huv huz hvz witness
  change Solved w a
  have all (i) : (color w i).card=N := by
    simpa [color, Fin.is_lt] using balanced i
  have quotas : a u + a v + a z = N := by
    rw [← hasum,Fin.sum_univ_three]
    fin_cases u <;> fin_cases v <;> fin_cases z <;> first | contradiction | (simp <;> omega)
  let S := color w u
  let rank := fun (x : Fin L) => Fin.ofNat N ((S.filter fun h => h<x).card)
  let gaps := fun (i : Fin 3) (j : Fin N) => ((color w i).filter fun x => rank x=j).card
  let cnt (x : Fin L) := (Finset.univ.filter fun h : Fin L => h.val<x.val ∧ w h=u).card
  have hrank (x : Fin L) : Fin.ofNat N (cnt x) = rank x := by
    unfold rank cnt S color
    congr 2
    ext h
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def,and_comm]
  obtain ⟨s,hs⟩ := witness
  let X := ∑ j ∈ Finset.range (a u-1), gaps v (s+Fin.ofNat N j)
  let Y := ∑ j ∈ Finset.range (a u-1), gaps z (s+Fin.ofNat N j)
  have hchoice : (a v*(N-Y)+a z*(N-X)≤(N-X)*(N-Y) ∧ a v≤N-X ∧ a z≤N-Y) ∨
      (a u=a v ∧ Y≤a u) := by
    simpa only [X,Y,gaps,color,← hrank,cnt,Fin.val_castSucc] using hs
  let k := max 1 (a u)
  have hN := NeZero.pos N
  have hk : 0<k := by dsimp [k]; omega
  have hkN : k≤N := by dsimp [k]; omega
  have hkm : k-1=a u-1 := by dsimp [k]; omega
  let r := s-1
  let e := S.orderEmbOfFin (all u)
  let p := e r
  let q := e (Fin.ofNat N (r.val+(k-1)))
  let P := CakeArc.segment p q
  have hmu : (inside w u P).card=k := by
    have hm := CakeArc.marked_count S (all u) r hk hkN (fun _ => True)
    simpa [inside,P,p,q,e,S] using hm
  have foreign (i : Fin 3) (hi : u ≠ i) : (inside w i P).card =
      ∑ j ∈ Finset.range (a u-1), gaps i (s+Fin.ofNat N j) := by
    have hd : Disjoint S (color w i) := by
      apply Finset.disjoint_left.mpr
      intro x hx hi'
      have h1 : w x=u := (Finset.mem_filter.mp hx).2
      have h2 : w x=i := (Finset.mem_filter.mp hi').2
      exact hi (h1.symm.trans h2)
    have hm := CakeArc.foreign_count S (color w i) (all u) hd r hk hkN
    dsimp only at hm
    change (inside w i P).card = ∑ j ∈ Finset.range (k-1), gaps i ((r+1)+Fin.ofNat N j) at hm
    simpa only [r,sub_add_cancel,hkm] using hm
  have hmv : (inside w v P).card=X := foreign v huv
  have hmz : (inside w z P).card=Y := foreign z huz
  have compl (i) : (inside w i P).card + (outside w i P).card = N :=
    (Finset.card_filter_add_card_filter_not (s := color w i) (fun x => x∈P)).trans (all i)
  have hout (i) : (outside w i P).card = N-(inside w i P).card := by have := compl i; omega
  have hv := hout v
  have hz := hout z
  rw [hmv] at hv
  rw [hmz] at hz
  have useU := allocate w a p q u v z huv huz hvz
  change a u ≤ (inside w u P).card → a v ≤ (outside w v P).card → a z ≤ (outside w z P).card →
    a v*(outside w z P).card+a z*(outside w v P).card ≤ (outside w v P).card*(outside w z P).card →
    Solved w a at useU
  rw [hmu,hv,hz] at useU
  have hu : a u≤k := le_max_right .. 
  rcases hchoice with ⟨budget,hb,hc⟩|⟨eq,hy⟩
  · exact useU hu hb hc budget
  · by_cases hx : X≤a u
    · exact useU hu (by omega) (by omega) (common_budget (by omega) (by omega))
    · have hap : 0<a u := by
        by_contra! h
        have haz : a u=0 := by omega
        have : X=0 := by simp [X,haz]
        omega
      have hkeq : k=a u := by dsimp [k]; omega
      have hxu := hout u
      rw [hmu,hkeq] at hxu
      have useV := allocate w a p q v u z (Ne.symm huv) hvz huz
      change a v ≤ (inside w v P).card → a u ≤ (outside w u P).card → a z ≤ (outside w z P).card →
        a u*(outside w z P).card+a z*(outside w u P).card ≤ (outside w u P).card*(outside w z P).card →
        Solved w a at useV
      rw [hmv,hxu,hz] at useV
      exact useV (by omega) (by omega) (by omega) (common_budget (by omega) (by omega))

end CakeAllocation

theorem OMA.solution : OMA.R_arxiv_1909_07141_R1_H1_R1_H1_R1.H2 :=
  CakeAllocation.glue_primary
