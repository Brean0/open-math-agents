import OMAStatements.S_mo_285146

namespace NoetherianFactors

/-- A homomorphism from a finite product to a nonzero connected ring factors through one
coordinate.  Surjectivity of the original homomorphism descends to that coordinate. -/
theorem factors_through_coordinate {R : Type} [CommRing R] [Nontrivial R]
    (hc : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    {ι : Type} [Fintype ι] (A : ι → Type) [∀ i, CommRing (A i)]
    (f : (∀ i, A i) →+* R) (hf : Function.Surjective f) :
    ∃ i, ∃ g : A i →+* R, f = g.comp (Pi.evalRingHom A i) ∧ Function.Surjective g := by
  classical
  let E : ι → (∀ i, A i) := fun i => Pi.single i 1
  have hE (i) : IsIdempotentElem (E i) := by
    change Pi.single i 1 * Pi.single i 1 = _
    rw [← Pi.single_mul, one_mul]
  have hs : ∑ i, E i = 1 := Finset.univ_sum_single (1 : ∀ i, A i)
  have hex : ∃ i, f (E i) = 1 := by
    by_contra! hn
    have hz (i) : f (E i) = 0 := (hc _ ((hE i).map f)).resolve_right (hn i)
    have hh := congrArg f hs
    rw [map_sum, map_one] at hh
    simp [hz] at hh
  obtain ⟨i,hi⟩ := hex
  let g : A i →+* R :=
    { toFun := fun x => f (Pi.single i x)
      map_one' := hi
      map_zero' := by simp
      map_mul' := fun x y => by rw [Pi.single_mul, map_mul]
      map_add' := fun x y => by rw [Pi.single_add, map_add] }
  have hfac (x : ∀ i, A i) : g (x i) = f x := by
    change f (Pi.single i (x i)) = f x
    calc
      _ = f (E i * x) := by
        congr 1
        simpa [E] using (Pi.single_mul_left (i := i) (f := x) (1 : A i))
      _ = f x := by rw [map_mul, hi, one_mul]
  refine ⟨i,g,RingHom.ext (fun x => (hfac x).symm),?_⟩
  intro r
  obtain ⟨x,rfl⟩ := hf r
  exact ⟨x i,hfac x⟩

/-- Conversely, the finite-product cover conjecture implies its connected single-domain form. -/
theorem connectedCoverOfFiniteCover (h : type_of% @OMA.S_mo_285146.main) :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    (∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) →
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D)
      (g : D →+* R), Function.Surjective g := by
  intro R _ _ hc
  rcases subsingleton_or_nontrivial R with h0 | hn
  · exact ⟨ℤ, inferInstance, inferInstance, inferInstance, Int.castRingHom R,
      fun r => ⟨0,Subsingleton.elim _ _⟩⟩
  · obtain ⟨n,D,ring,dom,noeth,f,hf⟩ := h R
    obtain ⟨i,g,_,hg⟩ := factors_through_coordinate hc D f hf
    exact ⟨D i, ring i, dom i, noeth i, g, hg⟩

#print axioms factors_through_coordinate
#print axioms connectedCoverOfFiniteCover

end NoetherianFactors
