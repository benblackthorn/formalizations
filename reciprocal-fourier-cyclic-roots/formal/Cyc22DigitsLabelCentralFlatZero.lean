module

public import Cyc22DigitsLabelCentralFlatBook
public import Cyc22DigitsLabelCentralFlatPrices
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

theorem column_codes : Fintype.card ColumnCode = 44 := by
  rw [← Finset.card_univ,← Finset.card_image_of_injective _ physical_inj,physical_card]

/-- The 55 choices are actual two-sets, not ordered pairs.
No division by any unverified stabilizer enters the sum. -/
theorem minority_sum (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ) (b : Bool)
    (p : ColumnCode) :
    (∑ Y ∈ keyPairs, ∑ T ∈ keyPairs, slotPrice q f w (pairedRow b T Y,physicalColumn p)) =
      55*(f (0,0) + 3*f (1,0) + 6*f (2,1)) := by
  rw [Finset.sum_congr rfl (omission_sum q f w b p),Finset.sum_const,pairs_card,
    nsmul_eq_mul]; norm_num

theorem sector_zero (q : C22ProjectiveRoot) : SectorCheck q 0 := by
  intro f w
  rw [book_sum]
  have hb : Fintype.card Bool = 2 := by decide
  simp only [minority_sum,Finset.sum_const,Finset.card_univ,column_codes,hb,nsmul_eq_mul]
  change ((2 : ℕ) : ℤ) * (((44 : ℕ) : ℤ) * (55*(f (0,0) + 3*f (1,0) + 6*f (2,1)))) =
    4840 * f (0,0) + (3*4840)*f (1,0) + 0*f (0,1) + (6*4840)*f (2,1) + 0*w
  norm_num; ring

/-- Remove just index 0 from the remaining central obligations. -/
theorem after_zero {q : C22ProjectiveRoot}
    (rest : ∀ i : Fin 8, i ≠ 0 → SectorCheck q i) :
    FrontHistogram q ∧ FrontJoint q := by
  apply direct_of_sectors
  intro i
  by_cases hi : i = 0
  · rw [hi]
    exact sector_zero q
  exact rest i hi

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
