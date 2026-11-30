import Mathlib

namespace NoetherianFactors

def HasFiniteConnectedFactors (R : Type) [CommRing R] : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (A : ι → Type)
    (_ : ∀ i, CommRing (A i)) (_ : ∀ i, IsNoetherianRing (A i)),
    (∀ i, ∀ e : A i, IsIdempotentElem e → e = 0 ∨ e = 1) ∧
      Nonempty (R ≃+* ∀ i, A i)

private theorem single (R : Type) [CommRing R] [IsNoetherianRing R]
    (hc : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : HasFiniteConnectedFactors R := by
  exact ⟨Unit, inferInstance, fun _ => R, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => hc, ⟨(RingEquiv.piUnique (fun _ : Unit => R)).symm⟩⟩

private theorem join {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (e : R ≃+* S × T) (hS : HasFiniteConnectedFactors S) (hT : HasFiniteConnectedFactors T) :
    HasFiniteConnectedFactors R := by
  obtain ⟨ι, fi, A, ar, an, ha, ⟨ea⟩⟩ := hS
  obtain ⟨κ, fk, B, br, bn, hb, ⟨eb⟩⟩ := hT
  let C : ι ⊕ κ → Type := Sum.elim A B
  let cr : ∀ i, CommRing (C i) := fun i => by cases i with
    | inl a => exact ar a
    | inr b => exact br b
  let cn : ∀ i, IsNoetherianRing (C i) := fun i => by cases i with
    | inl a => exact an a
    | inr b => exact bn b
  have hc (i) : ∀ x : C i, IsIdempotentElem x → x = 0 ∨ x = 1 := by
    cases i with
    | inl a => exact ha a
    | inr b => exact hb b
  let split : (∀ i, C i) ≃+* (∀ i, A i) × (∀ i, B i) :=
    { Equiv.sumPiEquivProdPi C with
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨ι ⊕ κ, inferInstance, C, cr, cn, hc, ⟨(e.trans (ea.prodCongr eb)).trans split.symm⟩⟩

private theorem larger_kernel {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) {e : S} (he : e ≠ 0) :
    RingHom.ker f < RingHom.ker ((Ideal.Quotient.mk (Ideal.span {e})).comp f) := by
  apply lt_of_le_of_ne
  · intro a ha
    change Ideal.Quotient.mk _ (f a) = 0
    rw [RingHom.mem_ker.mp ha, map_zero]
  · intro h
    obtain ⟨r,hr⟩ := hf e
    have hm : r ∈ RingHom.ker ((Ideal.Quotient.mk (Ideal.span {e})).comp f) := by
      change Ideal.Quotient.mk _ (f r) = 0
      rw [hr, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    rw [← h] at hm
    exact he (hr ▸ RingHom.mem_ker.mp hm)

/-- A commutative Noetherian ring is a finite product of rings with no nontrivial idempotent. -/
theorem finiteConnectedFactors (R : Type) [CommRing R] [IsNoetherianRing R] :
    HasFiniteConnectedFactors R := by
  classical
  have aux (I : Ideal R) : ∀ (S : Type) [CommRing S] [IsNoetherianRing S]
      (f : R →+* S), Function.Surjective f → RingHom.ker f = I → HasFiniteConnectedFactors S := by
    induction I using WellFoundedGT.induction with
    | ind I ih =>
      intro S _ _ f hf hI
      by_cases hc : ∀ x : S, IsIdempotentElem x → x = 0 ∨ x = 1
      · exact single S hc
      push Not at hc
      obtain ⟨e, he, he0, he1⟩ := hc
      have he' : 1-e ≠ 0 := sub_ne_zero.mpr he1.symm
      have next (x : S) (hx : x ≠ 0) : HasFiniteConnectedFactors (S ⧸ Ideal.span {x}) := by
        let g := (Ideal.Quotient.mk (Ideal.span {x})).comp f
        have hg : I < RingHom.ker g := hI ▸ larger_kernel f hf hx
        exact ih _ hg _ g ((Ideal.Quotient.mk_surjective).comp hf) rfl
      apply join (AlgEquiv.prodQuotientOfIsIdempotentElem S he he.one_sub (by simp) ?_).toRingEquiv
        (next e he0) (next (1-e) he')
      rw [mul_sub,mul_one,he.eq,sub_self]
  exact aux _ R (RingHom.id R) Function.surjective_id rfl

#print axioms finiteConnectedFactors

end NoetherianFactors
