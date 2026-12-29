module

public import RFAffineEquiv

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L)
  {S : Type*} [CommRing S] [Algebra ℂ S]

variable {A : Type*} [CommRing A] [Algebra ℂ A] (f : S →ₐ[ℂ] A)
  (η : I → ℂ) (ht : ∑ i, η i = 0)

omit [Fintype I] [DecidableEq I] in
theorem at_map (t : P.K → S) (g : Dual ℂ E) :
    f (P.atCoords t g) = P.atCoords (f ∘ t) g := by
  simp only [at_apply, map_add, AlgHom.commutes, map_sum, map_smul, Function.comp_apply]

omit [DecidableEq I] in
theorem system_map (v : P.J → S) (j : P.J) :
    f (P.system η v j) = P.system η (f ∘ v) j := by
  rcases j with k | i
  · exact form_map (L := L) f η (P.invs v) (P.b k)
  · change f (P.atCoords (P.x v) (L i) * P.invs v i - 1) = _
    rw [map_sub, map_mul, at_map, map_one]; rfl

/-- Image of a patch solution under change of coefficients. -/
noncomputable abbrev changeRoot (v : P.Roots η S) : P.Roots η A :=
  ⟨f ∘ v.val, fun i => by rw [← system_map, v.property, map_zero]⟩

omit [DecidableEq I] in
theorem ordinary_natural (v : P.Roots η S) :
    changeNormal f (P.ordinary η ht S v) = P.ordinary η ht A (P.changeRoot f η v) := by
  apply normal_unique
  apply LinearMap.ext
  intro g
  rw [change_z, ordinary_z, ordinary_z, at_map]; rfl

omit [DecidableEq I] in
theorem ordinary_symm_natural (p : Normal L (L P.j) η S) :
    P.changeRoot f η ((P.ordinary η ht S).symm p) =
      (P.ordinary η ht A).symm (changeNormal f p) := by
  apply (P.ordinary η ht A).injective
  rw [← ordinary_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
