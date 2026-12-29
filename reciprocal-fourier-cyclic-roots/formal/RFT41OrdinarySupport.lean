module

public import RFT41OrdinaryImage

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

variable (n : ℕ)

/-- The entire simplex lies in one member of the two-set cover. -/
abbrev fits (z : simplexQ.{u} n ⟶ TopCat.of (s ∪ t : Set A)) : Prop :=
  (∀ p, (z p).val ∈ s) ∨ (∀ p, (z p).val ∈ t)

theorem cell_factor {U V : Set A} (h : U ⊆ V) (z : simplexQ.{u} n ⟶ TopCat.of V)
    (hz : ∀ p, (z p).val ∈ U) :
    ∃ x : simplexQ.{u} n ⟶ TopCat.of U, x ≫ topInc h = z := by
  let x : simplexQ.{u} n ⟶ TopCat.of U := TopCat.ofHom
    (⟨fun p => ⟨(z p).val, hz p⟩,
      (continuous_subtypeVal.comp z.hom.continuous).subtype_mk hz⟩ :
        ContinuousMap (simplexQ.{u} n) ↥U)
  exact ⟨x, TopCat.ext fun _ => Subtype.ext rfl⟩

theorem cell_covered (z : simplexQ.{u} n ⟶ TopCat.of (s ∪ t : Set A))
    (hz : fits s t n z) (a : coeffQ.{u}) :
    (cell n z).hom a ∈ smallRange s t n := by
  rcases hz with h | h
  · obtain ⟨x, rfl⟩ := cell_factor n Set.subset_union_left z h
    rw [← cell_post]
    exact small_left s t n ((cell n x).hom a)
  · obtain ⟨y, rfl⟩ := cell_factor n Set.subset_union_right z h
    rw [← cell_post]
    exact small_right s t n ((cell n y).hom a)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
