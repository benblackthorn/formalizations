module

public import Cyc22PaleyFourCodes
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem four_row_injective : Function.Injective fourRow := by
  rintro ⟨w,i,b⟩ ⟨z,j,c⟩ e
  have he := congrArg (fun U => keys U 0) e
  have ho := congrArg (fun U => keys U 1) e
  cases b <;> cases c <;> simp only [fourRow,pack_even,pack_odd] at he ho
  · have hz := Finset.singleton_inj.mp ho
    subst z
    rw [four_triple_unique he]
  · have hk := congrArg Finset.card he
    rw [four_triple_size,Finset.card_singleton] at hk
    exact ((by decide : (3 : ℕ) ≠ 1) hk).elim
  · have hk := congrArg Finset.card he
    rw [four_triple_size,Finset.card_singleton] at hk
    exact ((by decide : (1 : ℕ) ≠ 3) hk).elim
  · have hz := Finset.singleton_inj.mp he
    subst z
    rw [four_triple_unique ho]

theorem four_col_injective : Function.Injective fourCol := by
  rintro ⟨w,i⟩ ⟨z,j⟩ e
  have he := congrArg (fun U => keys U 0) e
  have ho := congrArg (fun U => keys U 1) e
  simp only [fourCol,pack_even,pack_odd] at he ho
  obtain ⟨hw,hi⟩ := four_wings_unique he
  obtain ⟨_,hj⟩ := four_wings_unique ho
  exact Prod.ext hw (Subtype.ext (Prod.ext hi hj))

/-- Set of all encoded four-position row masks. -/
@[expose] def fourRows := Finset.univ.image fourRow
/-- Set of all encoded four-position column masks. -/
@[expose] def fourCols := Finset.univ.image fourCol

theorem four_rows_size : fourRows.card = 110 := by
  rw [fourRows,Finset.card_image_of_injective _ four_row_injective,Finset.card_univ]
  change Fintype.card (F × Fin 5 × Bool) = 110
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card,Fintype.card_fin,Fintype.card_bool]

theorem four_offsets_size : Fintype.card FourOffsets = 20 := by decide

theorem four_cols_size : fourCols.card = 220 := by
  rw [fourCols,Finset.card_image_of_injective _ four_col_injective,Finset.card_univ]
  change Fintype.card (F × FourOffsets) = 220
  rw [Fintype.card_prod,ZMod.card,four_offsets_size]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
