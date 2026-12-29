module

public import Cyc22PaleyFourTag
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Inverse on actual ordered masks, including the transpose bit.
Choice is used only after existence and uniqueness have been proved. -/
@[expose] def fourEquiv (q : C22ProjectiveRoot) : FourTag ≃ ↥(positiveSites q 4 4) where
  toFun t := ⟨fourCode t,four_code_positive q t⟩
  invFun p := Classical.choose (four_decode p.property)
  left_inv t := four_code_injective (Classical.choose_spec (four_decode (four_code_positive q t)))
  right_inv p := Subtype.ext (Classical.choose_spec (four_decode p.property))

theorem four_row_card : Fintype.card FourRow = 110 := by
  rw [← four_rows_size,fourRows,Finset.card_image_of_injective _ four_row_injective,
    Finset.card_univ]

theorem four_col_card : Fintype.card FourCol = 220 := by
  rw [← four_cols_size,fourCols,Finset.card_image_of_injective _ four_col_injective,
    Finset.card_univ]

theorem four_four_count (q : C22ProjectiveRoot) : (positiveSites q 4 4).card = 48400 := by
  rw [← Fintype.card_coe,← Fintype.card_congr (fourEquiv q)]
  change Fintype.card (FourRow × FourCol × Bool) = 48400
  rw [Fintype.card_prod FourRow (FourCol × Bool),Fintype.card_prod FourCol Bool,
    four_row_card,four_col_card,Fintype.card_bool]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
