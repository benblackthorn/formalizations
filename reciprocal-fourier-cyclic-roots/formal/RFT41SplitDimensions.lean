module

public import RFT41SplitExact

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre ProductRow

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

theorem add_cuts (hy : Module.Finite ℂ (CoordRing (eraseRows P d)))
    (hg : Module.Finite ℂ (CoordRing (sliceRows P d))) :
    Module.Finite ℂ (CoordRing (ProductPencil.centre P d)) ∧
      finrank ℂ (CoordRing (ProductPencil.centre P d)) =
        finrank ℂ (CoordRing (eraseRows P d)) + finrank ℂ (CoordRing (sliceRows P d)) := by
  let : Module.Finite ℂ (CoordRing (eraseRows P d)) := hy
  let : Module.Finite ℂ (CoordRing (sliceRows P d)) := hg
  obtain ⟨hi, he, hs⟩ := sequence P d hy
  have hr : Module.rank ℂ (CoordRing (ProductPencil.centre P d)) =
      ↑(finrank ℂ (CoordRing (eraseRows P d)) + finrank ℂ (CoordRing (sliceRows P d))) := by
    rw [LinearMap.rank_eq_of_surjective hs, he, rank_range_of_injective _ hi,
      Nat.cast_add, finrank_eq_rank, finrank_eq_rank]
  exact ⟨Module.finite_of_rank_eq_nat hr, Module.finrank_eq_of_rank_eq hr⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
