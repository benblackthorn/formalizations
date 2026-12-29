module

public import Cyc22PaleySevenFiveScaleRecovery

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → ends

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

/-- Orientation, center and radius index of the five-site row family. -/
abbrev RowID := Bool × F × Fin 5
/-- Color, column center and index of one of ten steps. -/
abbrev ColID := Bool × F × Fin 10

/-- Translated and dilated copy of the wider row pattern. -/
abbrev wider (y : F) (i : Fin 5) := liftRows y (fourRay i) cross
/-- Short row set at the chosen center and radius. -/
abbrev narrow (y : F) (i : Fin 5) := SixField.shorter y (fourRay i)
/-- Row sites from the wider and narrower patterns with the specified parity. -/
abbrev rowAt (r : RowID) := slot r.1 (wider r.2.1 r.2.2) (narrow r.2.1 r.2.2)
/-- Column sites assembled from the red and blue sets at one step. -/
abbrev colAt (c : ColID) :=
  pack (red c.1 c.2.1 (SixField.step c.2.2)) (blue c.1 c.2.1 (SixField.step c.2.2))
/-- Masks recovered from the chosen row and column indices. -/
abbrev readPair (t : RowID × ColID) : Masks := (rowAt t.1,colAt t.2)

theorem wide_size (y : F) (i : Fin 5) : (wider y i).card = 5 := by
  rw [wider,liftRows,Finset.card_image_of_injective _ (SixField.affine_inj y (four_ray_ne i))]
  exact cross_size

theorem thin_size (y : F) (i : Fin 5) : (narrow y i).card = 2 := SixField.short_size y i

theorem nested (y : F) (i : Fin 5) : narrow y i ⊆ wider y i := by
  rw [narrow,← ends_read]
  exact Finset.image_subset_image (show ends ⊆ cross by decide)

theorem pack_left (M N : Keys) : majority (pack M N) = max M.card N.card := by
  rw [← key_majority,pack_even,pack_odd]

theorem pack_both (M N : Keys) : doubles (pack M N) = (M ∩ N).card := by
  rw [← key_inter,pack_even,pack_odd]

theorem row_at (r : RowID) :
    (rowAt r).card = 7 ∧ majority (rowAt r) = 5 ∧ doubles (rowAt r) = 2 := by
  rcases r with ⟨b,y,i⟩
  cases b
  · change (pack (narrow y i) (wider y i)).card = 7 ∧
      majority (pack (narrow y i) (wider y i)) = 5 ∧ doubles (pack (narrow y i) (wider y i)) = 2
    rw [pack_size,pack_left,pack_both,Finset.inter_eq_left.mpr (nested _ _),
      wide_size,thin_size]
    decide
  change (pack (wider y i) (narrow y i)).card = 7 ∧
    majority (pack (wider y i) (narrow y i)) = 5 ∧ doubles (pack (wider y i) (narrow y i)) = 2
  rw [pack_size,pack_left,pack_both,Finset.inter_eq_right.mpr (nested _ _),
    wide_size,thin_size]
  decide

theorem col_at (c : ColID) :
    (colAt c).card = 8 ∧ majority (colAt c) = 4 ∧
      doubles (colAt c) = if c.1 then 1 else 0 := by
  rcases c with ⟨b,z,j⟩
  have h := SixField.step_ne j
  change (pack (red b z _) (blue b z _)).card = 8 ∧
    majority (pack (red b z _) (blue b z _)) = 4 ∧
    doubles (pack (red b z _) (blue b z _)) = if b then 1 else 0
  rw [pack_size,pack_left,pack_both,column_overlap b z h,
    red_size b z h,blue,red_size b z (neg_ne_zero.mpr h)]
  exact ⟨rfl,rfl,rfl⟩

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
