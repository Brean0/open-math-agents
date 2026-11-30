/- Kernel-checked companion to the projection proof for Mingda Qiao’s MathOverflow question 361613. -/
import Mathlib

open Finset
open scoped BigOperators

namespace GridBandwidth

/-- Width-n closed strips in the scaled integer projection. -/
def strip {n : ℕ} (f : Fin n → ℤ) (a : ℤ) : Finset (Fin n) :=
  univ.filter fun x => a ≤ f x ∧ f x ≤ a+n

/-- A layout produced by sorting the projections. Its span for each nearby pair
is at most the population of the heaviest closed strip minus one. -/
theorem sorted_layout {n L : ℕ} (f : Fin n → ℤ)
    (bound : ∀ a : ℤ, (strip f a).card ≤ L) :
    ∃ π : Equiv.Perm (Fin n), ∀ u v, |f u-f v| ≤ n →
      (π u).val ≤ (π v).val + (L-1) := by
  let s := Tuple.sort f
  refine ⟨s.symm,?_⟩
  intro u v huv
  let i := s.symm u
  let j := s.symm v
  change i.val ≤ j.val + (L-1)
  by_cases h : i ≤ j
  · exact (Fin.le_iff_val_le_val.mp h).trans (Nat.le_add_right _ _)
  have hj : j ≤ i := le_of_lt (lt_of_not_ge h)
  have hmono : Monotone (f ∘ s) := Tuple.monotone_sort f
  have hf : f u ≤ f v+n := by have hh := (abs_le.mp huv).2; omega
  have hset : (Icc j i).image s ⊆ strip f (f v) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hr⟩ := mem_Icc.mp hz
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · simpa [Function.comp_apply,j] using hmono hl
    · apply le_trans _ hf
      simpa [Function.comp_apply,i] using hmono hr
  have hcard := (card_le_card hset).trans (bound (f v))
  rw [card_image_of_injective _ s.injective, Fin.card_Icc] at hcard
  omega

/-- The incidence form of Cauchy–Schwarz. Here, all sets are represented on
the same finite vertex type, so repeated incidences are counted with multiplicity. -/
theorem incidence {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] (E : I → Finset V) :
    (∑ i, (E i).card : ℝ)^2 ≤ Fintype.card V * ∑ i, ∑ j, ((E i ∩ E j).card : ℝ) := by
  classical
  let m (v : V) (i : I) : ℝ := if v ∈ E i then 1 else 0
  have hcard (i : I) : ((E i).card : ℝ) = ∑ v, m v i := by simp [m]
  have hpair (i j : I) : ((E i ∩ E j).card : ℝ) = ∑ v, m v i*m v j := by
    have eq (v : V) : m v i * m v j = (if v ∈ E i ∩ E j then (1:ℝ) else 0) := by
      by_cases hi : v ∈ E i <;> by_cases hj : v ∈ E j <;> simp [m,hi,hj]
    simp_rw [eq]
    simp only [Finset.sum_boole]
    have heq : (univ.filter (fun v : V => v ∈ E i ∩ E j)) = E i ∩ E j := by ext x; simp
    rw [heq]
  simp_rw [hcard,hpair]
  rw [Finset.sum_comm (s := univ (α := I)) (t := univ (α := V))]
  calc
    _ ≤ (Fintype.card V : ℝ) * ∑ v, (∑ i, m v i)^2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v => ∑ i, m v i))
    _ = _ := by
      congr 1
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]

/-- Integer projection at the slope 2i/n - 1, scaled by n. -/
def height (n i : ℕ) (u : ℤ × ℤ) : ℤ := (n : ℤ)*u.2 - (2*(i:ℤ)-n)*u.1

/-- A finite lattice set in the intersection of two closed projection strips
contains at most 2(n/(j-i)+1) points. The two extremal columns control its width.
Within a column the parity of y distinguishes all points. -/
theorem lattice_strip_intersection (n i j : ℕ) (hn : 0 < n) (hij : i < j)
    (S : Finset (ℤ × ℤ)) (a b : ℤ)
    (hi : ∀ u ∈ S, a ≤ height n i u ∧ height n i u ≤ a+n)
    (hj : ∀ u ∈ S, b ≤ height n j u ∧ height n j u ≤ b+n) :
    (S.card : ℝ) ≤ 2 * ((n:ℝ)/((j:ℝ)-i) + 1) := by
  have hd : (0:ℝ) < (j:ℝ)-i := by exact_mod_cast (Int.sub_pos_of_lt (by exact_mod_cast hij) : 0 < (j:ℤ)-i)
  rcases S.eq_empty_or_nonempty with h | hS
  · rw [h]; simp only [card_empty, Nat.cast_zero]; positivity
  obtain ⟨l,hl,hmin⟩ := S.exists_min_image Prod.fst hS
  obtain ⟨r,hr,hmax⟩ := S.exists_max_image Prod.fst hS
  have hlr := hmin r hr
  have hwidth : ((j:ℤ)-i)*(r.1-l.1) ≤ n := by
    obtain ⟨hil,hir⟩ := hi l hl
    obtain ⟨hill,hirr⟩ := hi r hr
    obtain ⟨hjl,hjr⟩ := hj l hl
    obtain ⟨hjll,hjrr⟩ := hj r hr
    unfold height at *
    nlinarith only [hirr,hil,hjr,hjll]
  have hbox := Finset.card_le_card_of_injOn (s := S)
      (t := (Icc l.1 r.1) ×ˢ (Icc (0:ℤ) 1)) (fun u : ℤ × ℤ => (u.1,u.2%2))
      (by intro u hu; exact mem_product.mpr ⟨mem_Icc.mpr ⟨hmin u hu,hmax u hu⟩,mem_Icc.mpr ⟨by change 0 ≤ u.2%2; omega, by change u.2%2 ≤ 1; omega⟩⟩)
      (by
        intro u hu v hv huv
        change (u.1,u.2%2) = (v.1,v.2%2) at huv
        have hx : u.1=v.1 := Prod.mk.inj huv |>.1
        have hyr : u.2%2=v.2%2 := Prod.mk.inj huv |>.2
        have hvv := hi v hv
        have huu := hi u hu
        have hnz : 0 < (n:ℤ) := by exact_mod_cast hn
        unfold height at hvv huu
        rw [hx] at huu
        have hy1 : u.2-v.2 ≤ 1 := by
          by_contra! hc
          nlinarith [mul_pos hnz (show 0 < u.2-v.2-1 by omega)]
        have hy2 : v.2-u.2 ≤ 1 := by
          by_contra! hc
          nlinarith [mul_pos hnz (show 0 < v.2-u.2-1 by omega)]
        exact Prod.ext hx (by omega))
  rw [Finset.card_product] at hbox
  have hiw : (l.1 : ℤ) ≤ r.1 + 1 := by omega
  have hh : (S.card:ℤ) ≤ (r.1+1-l.1)*2 := by
    have aux : ((S.card:ℕ):ℤ) ≤ ((Icc l.1 r.1).card:ℤ)*((Icc (0:ℤ) 1).card:ℤ) := by exact_mod_cast hbox
    rw [Int.card_Icc_of_le _ _ hiw] at aux
    norm_num [Int.card_Icc] at aux
    exact aux
  have hrw : ((j:ℝ)-i)*((r.1:ℝ)-l.1) ≤ n := by exact_mod_cast hwidth
  have hrb : (S.card:ℝ) ≤ ((r.1:ℝ)+1-l.1)*2 := by exact_mod_cast hh
  have hdiv : ((r.1:ℝ)-l.1) ≤ (n:ℝ)/((j:ℝ)-i) :=
    (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using hrw)
  linarith

end GridBandwidth

open Finset
open scoped BigOperators

namespace GridBandwidth

/-- One orientation of the pairwise strip bound, indexed by positive distance. -/
noncomputable def kernel (n i j : ℕ) : ℝ :=
  ∑ d ∈ range (n-1), if j = i+(d+1) then 2*((n:ℝ)/(d+1)+1) else 0

theorem kernel_nonneg (n i j : ℕ) : 0 ≤ kernel n i j := by
  apply sum_nonneg
  intro d _
  split <;> positivity

theorem kernel_ge {n i j : ℕ} (hj : j<n) (hij : i<j) :
    2*((n:ℝ)/((j:ℝ)-i)+1) ≤ kernel n i j := by
  let d := j-1-i
  have he : j=i+(d+1) := by dsimp [d]; omega
  have hd : d ∈ range (n-1) := mem_range.mpr (by omega)
  have hd' : (j:ℝ)-i=d+1 := by
    have hz : (j:ℝ)=i+((d:ℝ)+1) := by exact_mod_cast he
    linarith
  rw [hd']
  unfold kernel
  have h := single_le_sum (f := fun e : ℕ => if j = i+(e+1) then 2*((n:ℝ)/(e+1)+1) else 0)
    (fun e _ => by split <;> positivity) hd
  simpa [he] using h

/-- The sum over starting and ending indices at a fixed positive distance. -/
theorem sum_step (n d : ℕ) (w : ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if j.val=i.val+d then w else 0) = (n-d:ℕ)*w := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n, if j.val=i+d then w else 0)]
  have hj (i : ℕ) : (∑ j : Fin n, if j.val=i+d then w else 0) = ∑ j ∈ range n, if j=i+d then w else 0 :=
    Fin.sum_univ_eq_sum_range (fun j => if j=i+d then w else 0) n
  simp_rw [hj]
  simp only [sum_ite_eq', mem_range]
  have hr : (range n).filter (fun i => i+d<n) = range (n-d) := by ext x; simp; omega
  rw [← sum_filter,hr]
  simp

noncomputable def harmonic (m : ℕ) : ℝ := ∑ d ∈ range m, (1:ℝ)/(d+1)

/-- Total contribution from the strictly upper triangle. -/
theorem sum_kernel_le (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, kernel n i.val j.val) ≤ 2*n^2*harmonic (n-1) := by
  unfold kernel harmonic
  calc
    _ = ∑ d ∈ range (n-1), ∑ i : Fin n, ∑ j : Fin n,
      if j.val=i.val+(d+1) then 2*((n:ℝ)/(d+1)+1) else 0 := by
        simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := range (n-1))]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro d hd
      have hle : d+1 ≤ n := by have := mem_range.mp hd; omega
      rw [sum_step,Nat.cast_sub hle,Nat.cast_add,Nat.cast_one]
      have hp : (0:ℝ)<d+1 := by positivity
      field_simp
      nlinarith [sq_nonneg ((d:ℝ)+1)]

end GridBandwidth

open Finset
open scoped BigOperators

namespace GridBandwidth

theorem max_strip {n : ℕ} (hn : 0<n) (f : Fin n → ℤ) :
    ∃ a : ℤ, (∀ z, (strip f z).card ≤ (strip f a).card) ∧ 0 < (strip f a).card := by
  classical
  let v : Fin n := ⟨0,hn⟩
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨v,mem_univ _⟩
  obtain ⟨w,_,hw⟩ := univ.exists_max_image (fun x => (strip f (f x)).card) hu
  refine ⟨f w,?_,?_⟩
  · intro z
    rcases (strip f z).eq_empty_or_nonempty with he | he
    · simp [he]
    obtain ⟨x,hx,hle⟩ := (strip f z).exists_min_image f he
    refine (card_le_card (show strip f z ⊆ strip f (f x) from ?_)).trans (hw x (mem_univ x))
    intro y hy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,hle y hy,by omega⟩
  · apply card_pos.mpr
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,le_rfl,by omega⟩⟩

/-- The nearest-neighbor relation on the square lattice (with harmless loops). -/
def adjacent (u v : ℤ × ℤ) : Prop :=
  (u.1=v.1 ∧ |u.2-v.2|≤1) ∨ (u.2=v.2 ∧ |u.1-v.1|≤1)

theorem height_adjacent {n : ℕ} (i : Fin n) {u v : ℤ × ℤ} (h : adjacent u v) :
    |height n i u-height n i v| ≤ n := by
  obtain ⟨hx,hy⟩ | ⟨hy,hx⟩ := h
  · have he : height n i u-height n i v=(n:ℤ)*(u.2-v.2) := by unfold height; rw [hx]; ring
    rw [he,abs_mul,abs_of_nonneg (by exact_mod_cast (Nat.zero_le n))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy (show (0:ℤ)≤n by positivity)
  · have he : height n i u-height n i v=((n:ℤ)-2*i.val)*(u.1-v.1) := by unfold height; rw [hy]; ring
    rw [he,abs_mul]
    have hi : (i.val:ℤ) < n := by exact_mod_cast i.isLt
    have hb : |(n:ℤ)-2*i.val| ≤ n := abs_le.mpr ⟨by omega,by omega⟩
    simpa only [mul_one] using mul_le_mul hb hx (abs_nonneg _) (by positivity)

theorem sum_intersections {n L : ℕ} (E : Fin n → Finset (Fin n))
    (hL : ∀ i, (E i).card=L)
    (hp : ∀ i j : Fin n, i<j →
      ((E i ∩ E j).card:ℝ) ≤ 2*((n:ℝ)/((j.val:ℝ)-i.val)+1)) :
    (∑ i, ∑ j, ((E i ∩ E j).card:ℝ)) ≤ n*L+4*n^2*harmonic (n-1) := by
  classical
  have hpoint (i j : Fin n) : ((E i ∩ E j).card:ℝ) ≤
      (if i=j then (L:ℝ) else 0) + kernel n i.val j.val + kernel n j.val i.val := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hk := (hp i j hij).trans (kernel_ge j.isLt hij)
      have hz := kernel_nonneg n j.val i.val
      simp only [if_neg hij.ne]; linarith
    · simp only [inter_self,if_pos,hL]
      linarith [kernel_nonneg n i.val i.val]
    · rw [inter_comm]
      have hk := (hp j i hji).trans (kernel_ge i.isLt hji)
      have hz := kernel_nonneg n i.val j.val
      simp only [if_neg hji.ne']; linarith
  apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hpoint i j))).trans
  simp_rw [sum_add_distrib]
  have swap : (∑ i : Fin n, ∑ j : Fin n, kernel n j.val i.val) =
      ∑ i : Fin n, ∑ j : Fin n, kernel n i.val j.val := sum_comm
  rw [swap]
  simp
  linarith [sum_kernel_le n]

/-- For every list of distinct lattice points a permutation bounds the rank gap
of each nearest-neighbor pair by twice the square root of n H_(n-1). -/
theorem square_grid_layout {n : ℕ} (hn : 0<n) (P : Fin n → ℤ × ℤ) (hinj : Function.Injective P) :
    ∃ π : Equiv.Perm (Fin n), ∀ u v, adjacent (P u) (P v) →
      (π u).val ≤ ((π v).val:ℝ) + 2*Real.sqrt (n*harmonic (n-1)) := by
  classical
  let f (i : Fin n) (v : Fin n) := height n i.val (P v)
  choose a ha hpos using fun i => max_strip hn (f i)
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨w,_,hle⟩ := univ.exists_min_image (fun i => (strip (f i) (a i)).card) hu
  let L := (strip (f w) (a w)).card
  have hL : ∀ i, L ≤ (strip (f i) (a i)).card := fun i => hle i (mem_univ _)
  choose E hsub hcard using fun i => exists_subset_card_eq (hL i)
  have hpair (i j : Fin n) (hij : i<j) : ((E i ∩ E j).card:ℝ) ≤ 2*((n:ℝ)/((j.val:ℝ)-i.val)+1) := by
    have aux := lattice_strip_intersection n i.val j.val hn hij ((E i ∩ E j).image P) (a i) (a j)
    rw [card_image_of_injective _ hinj] at aux
    apply aux
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp (hsub i (mem_inter.mp hx).1)).2
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp (hsub j (mem_inter.mp hx).2)).2
  have hcs := incidence E
  simp_rw [hcard] at hcs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hcs
  have hnn : (0:ℝ)<n := by exact_mod_cast hn
  have hbound := hcs.trans (mul_le_mul_of_nonneg_left (sum_intersections E hcard hpair) hnn.le)
  have hs : (L:ℝ)^2 ≤ L+4*n*harmonic (n-1) := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hnn)).mp
    nlinarith only [hbound]
  have hp : 1≤L := hpos w
  have hnon : 0 ≤ (n:ℝ)*harmonic (n-1) := by unfold harmonic; positivity
  have hroot := Real.sq_sqrt hnon
  have hsqrt : ((L-1:ℕ):ℝ) ≤ 2*Real.sqrt (n*harmonic (n-1)) := by
    rw [Nat.cast_sub hp,Nat.cast_one]
    have hl : 1≤(L:ℝ) := by exact_mod_cast hp
    nlinarith [Real.sqrt_nonneg ((n:ℝ)*harmonic (n-1)), sq_nonneg ((L:ℝ)-1)]
  obtain ⟨π,hπ⟩ := sorted_layout (f w) (ha w)
  refine ⟨π,fun u v huv => ?_⟩
  have hh := hπ u v (height_adjacent w huv)
  have hh' : ((π u).val:ℝ) ≤ (π v).val + ((L-1:ℕ):ℝ) := by exact_mod_cast hh
  linarith

#print axioms square_grid_layout
end GridBandwidth
