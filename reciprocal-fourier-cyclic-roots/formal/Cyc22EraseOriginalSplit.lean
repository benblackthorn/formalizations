module

public import Cyc22EraseBoundaryCriterion
public import Cyc22ErasePoints
public import RFT41C22LiteralPositive
public import Cyc22EraseLiveBillRoles

public section

/- Forward cyclic words and algebraic multiplicities, without
   identifying the interior algebra with its reduction. -/
namespace Cyc22.LengthInterface.Erasure.Scheme
open scoped BigOperators Classical
open RF.CyclicRootRoles (Ring22)
noncomputable section

variable {q : ℂ} {S : Type} [CommRing S] [Algebra ℂ S]

/-- Critical and boundary product decomposition with dimension and nilpotence conditions. -/
@[expose] def FullSplit (hq : IsPrimitiveRoot q 22) (r : S →ₐ[ℂ] Critical q central)
    (g : S) (p : ↥(roster q) → S →ₐ[ℂ] ℂ) : Prop :=
  Boundary g p ∧ Module.Finite ℂ Ring22 ∧
  Module.finrank ℂ Ring22 + (roster q).card = Module.finrank ℂ S ∧
  (IsReduced S ↔ IsReduced Ring22) ∧
  ∃ E : S ≃ₐ[ℂ] Ring22 × (↥(roster q) → ℂ),
    (∀ x, cyclicRows22Equiv hq (E x).1 = r x) ∧
    (∀ x i, (E x).2 i = p i x) ∧
    (∀ x, (E x).1 = 0 ↔ g*x = 0) ∧
    ∀ x, IsNilpotent x ↔ IsNilpotent (E x).1 ∧ ∀ i, p i x = 0

theorem original_split [Module.Finite ℂ S] (hq : IsPrimitiveRoot q 22)
    {r : S →ₐ[ℂ] Critical q central} {g : S} {p : ↥(roster q) → S →ₐ[ℂ] ℂ}
    (loc : Principal r g) (sep : Function.Injective p) (closed : ∀ i, p i g = 0)
    (joint : Function.Injective (readAll r p)) : FullSplit hq r g p := by
  let A : Ring22 ≃ₐ[ℂ] Critical q central := cyclicRows22Equiv hq
  let B := schemeEquiv loc sep closed joint
  let E : S ≃ₐ[ℂ] Ring22 × (↥(roster q) → ℂ) :=
    B.trans (AlgEquiv.prodCongr A.symm AlgEquiv.refl)
  have first (x : S) : A (E x).1 = r x := A.apply_symm_apply (r x)
  let : Module.Finite ℂ (Critical q central) :=
    Module.Finite.of_surjective r.toLinearMap loc.onto
  refine ⟨boundary_of_joint loc sep closed joint,
    Module.Finite.of_surjective A.symm.toLinearEquiv.toLinearMap A.symm.surjective,
    ?_,?_,E,first,fun _ _ => rfl,?_,?_⟩
  · have price := (price_iff loc sep closed).mpr joint
    rw [Fintype.card_coe] at price
    rw [A.toLinearEquiv.finrank_eq]
    exact price
  · refine (reduced_iff loc sep closed joint).trans ⟨?_,?_⟩
    · intro red
      let : IsReduced (Critical q central) := red
      exact isReduced_of_injective A A.injective
    · intro red
      let : IsReduced Ring22 := red
      exact isReduced_of_injective A.symm A.symm.injective
  · intro x
    calc
      (E x).1 = 0 ↔ A (E x).1 = 0 := (map_eq_zero_iff A A.injective).symm
      _ ↔ g*x = 0 := by rw [first x]; exact no_hidden_powers loc closed joint x
  · intro x
    rw [nilpotent_iff joint x,← first x,IsNilpotent.map_iff A.injective]

end
end Cyc22.LengthInterface.Erasure.Scheme
