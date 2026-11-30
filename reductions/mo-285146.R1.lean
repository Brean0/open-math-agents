import OMAStatements.S_mo_285146

/-!
# Reducing Noetherian domain covers to connected rings

The first step decomposes a Noetherian ring into connected factors. The second
asks for a single domain covering a connected ring. A finite product of those
covering maps gives the required surjection for an arbitrary Noetherian ring.
-/

namespace OMA.R_mo_285146_R1

/-- Connected components in the algebraic sense, detected by idempotents. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → Type) (_ : ∀ i, CommRing (A i))
      (_ : ∀ i, IsNoetherianRing (A i)),
      (∀ i, ∀ e : A i, IsIdempotentElem e → e = 0 ∨ e = 1) ∧
      Nonempty (R ≃+* ∀ i, A i)

/-- Does every connected Noetherian ring have a Noetherian domain cover? -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    (∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) →
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D)
      (f : D →+* R), Function.Surjective f

theorem main : H1 → H2 → type_of% @OMA.S_mo_285146.main := by
  classical
  intro decomposition connectedCover R _ _
  obtain ⟨ι, fi, A, rings, noeth, connected, ⟨equiv⟩⟩ := decomposition R
  choose D domainRings domains noetherian maps onto using
    fun i : ι => connectedCover (A i) (connected i)
  let assembled : (∀ i, D i) →+* (∀ i, A i) :=
    RingHom.pi fun i => (maps i).comp (Pi.evalRingHom D i)
  have surj : Function.Surjective assembled := by
    intro y
    exact ⟨fun i => (onto i (y i)).choose, funext fun i => (onto i (y i)).choose_spec⟩
  let reindex := (RingEquiv.piCongrLeft' D (Fintype.equivFin ι)).symm
  refine ⟨Fintype.card ι, fun j => D ((Fintype.equivFin ι).symm j),
    inferInstance, inferInstance, inferInstance,
    equiv.symm.toRingHom.comp (assembled.comp reindex.toRingHom), ?_⟩
  exact equiv.symm.surjective.comp (surj.comp reindex.surjective)

end OMA.R_mo_285146_R1
