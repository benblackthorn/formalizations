module

public import RFT41SplitRegular
public import RFT41SplitArrows

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre ProductRow

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

theorem through_include (a : CoordRing (sliceRows P d)) :
    onProduct P d (includeSlice P d a) =
      ProductRow.times ℂ (yslot P d) (linearSlot P d) (onG P d a) := by
  rw [includeSlice, LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply, AlgEquiv.toLinearMap_apply]

theorem through_delete (b : CoordRing (ProductPencil.centre P d)) :
    onY P d (toDeletion P d b) =
      ProductRow.drop ℂ (yslot P d) (linearSlot P d) (onProduct P d b) := by
  rw [toDeletion, LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply, AlgEquiv.toLinearMap_apply]

theorem middle :
    LinearMap.ker (toDeletion P d) = LinearMap.range (includeSlice P d) := by
  apply Submodule.ext
  intro b
  have he : toDeletion P d b = 0 ↔
      ProductRow.drop ℂ (yslot P d) (linearSlot P d) (onProduct P d b) = 0 := by
    rw [← through_delete, ← map_zero (onY P d), (onY P d).injective.eq_iff]
  rw [LinearMap.mem_ker, he, ← LinearMap.mem_ker, ProductRow.kernel,
    LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(onG P d).symm x, (onProduct P d).injective ?_⟩
    rw [through_include, AlgEquiv.apply_symm_apply, hx]
  · rintro ⟨x, rfl⟩
    exact ⟨onG P d x, (through_include P d x).symm⟩

/-- The actual maps on the original rows, before comparing ranks. -/
theorem sequence (hy : Module.Finite ℂ (CoordRing (eraseRows P d))) :
    Function.Injective (includeSlice P d) ∧
    LinearMap.ker (toDeletion P d) = LinearMap.range (includeSlice P d) ∧
    Function.Surjective (toDeletion P d) := by
  refine ⟨?_, middle P d, ?_⟩
  · intro a b h
    apply (onG P d).injective
    apply ProductRow.injective ℂ (yslot P d) (linearSlot P d) (y_regular P d hy)
    rw [← through_include, ← through_include, h]
  · intro y
    obtain ⟨b, hb⟩ := ProductRow.onto ℂ (yslot P d) (linearSlot P d) (onY P d y)
    refine ⟨(onProduct P d).symm b, (onY P d).injective ?_⟩
    rw [through_delete, AlgEquiv.apply_symm_apply, hb]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
