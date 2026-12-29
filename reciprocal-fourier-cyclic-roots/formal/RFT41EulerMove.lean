module

public import RFT41StepSpan
import Mathlib.Data.Finset.Image

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (d : I)

/-- Inject the old labels without altering the underlying occurrences. -/
abbrev carry (J : Finset (Old d)) : Finset I :=
  J.map (Function.Embedding.subtype (fun i : I => i ≠ d))

omit [Fintype I] [DecidableEq I] in
theorem carry_size (J : Finset (Old d)) : (carry d J).card = J.card :=
  Finset.card_map _

omit [Fintype I] [DecidableEq I] in
theorem carried (J : Finset (Old d)) (i : Old d) (hi : i ∈ J) :
    i.val ∈ carry d J := Finset.mem_map.mpr ⟨i, hi, rfl⟩

theorem carry_sub (J : Finset (Old d)) : carry d J ⊆ Finset.univ.erase d := by
  intro i hi
  exact Finset.mem_erase.mpr ⟨J.property_of_mem_map_subtype hi, Finset.mem_univ _⟩

theorem carry_omit (J : Finset (Old d)) : d ∉ carry d J :=
  fun h => (Finset.mem_erase.mp (carry_sub d J h)).1 rfl

theorem carry_cover (R : Finset I) (h : R ⊆ Finset.univ.erase d) :
    ∃ J : Finset (Old d), carry d J = R :=
  ⟨R.subtype (fun i => i ≠ d),
    Finset.subtype_map_of_mem (fun _i hi => (Finset.mem_erase.mp (h hi)).1)⟩

omit [FiniteDimensional ℂ E] [Fintype I] [DecidableEq I] in
theorem carry_span (J : Finset (Old d)) :
    rows L (carry d J) = rows (old L d) J := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact row_mem (old L d) J j hj
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact row_mem L _ i.val (carried d J i hi)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
