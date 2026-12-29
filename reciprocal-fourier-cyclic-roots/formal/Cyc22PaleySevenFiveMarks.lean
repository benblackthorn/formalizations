module

public import Cyc22PaleySevenFiveLift

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

theorem red_size (c : Bool) (z : F) {l : F} (hl : l ≠ 0) :
    (red c z l).card = 4 := by
  rw [red_as_image,liftRows,Finset.card_image_of_injective _ (SixField.affine_inj z hl)]
  cases c <;> decide

theorem column_overlap (c : Bool) (z : F) {l : F} (hl : l ≠ 0) :
    (red c z l ∩ blue c z l).card = if c then 1 else 0 := by
  have e : blue c z l = liftRows z l ((arm c).image fun t => -t) := by
    rw [blue,red_as_image]
    simp only [liftRows,Finset.image_image,Function.comp_def,neg_mul,mul_neg]
  rw [e,red_as_image,liftRows,liftRows,← Finset.image_inter _ _ (SixField.affine_inj z hl),
    Finset.card_image_of_injective _ (SixField.affine_inj z hl)]
  cases c <;> decide

theorem red_sum (c : Bool) (z : F) {l : F} (hl : l ≠ 0) (f : F → F) :
    (∑ x ∈ red c z l, f x) =
      if c then f z + (f (z+l) + (f (z+2*l) + f (z-3*l)))
      else f (z+2*l) + (f (z+5*l) + (f (z-4*l) + f (z-3*l))) := by
  rw [red_as_image,liftRows,Finset.sum_image (SixField.affine_inj z hl).injOn]
  cases c
  · have a : (2:F) ∉ ({5,-4,-3} : Keys) := by decide
    have b : (5:F) ∉ ({-4,-3} : Keys) := by decide
    have d : (-4:F) ∉ ({-3} : Keys) := by decide
    rw [show arm false = ({2,5,-4,-3} : Keys) from rfl,
      Finset.sum_insert a,Finset.sum_insert b,Finset.sum_insert d,Finset.sum_singleton]
    simp only [neg_mul,← sub_eq_add_neg]; rfl
  have a : (0:F) ∉ ({1,2,-3} : Keys) := by decide
  have b : (1:F) ∉ ({2,-3} : Keys) := by decide
  have d : (2:F) ∉ ({-3} : Keys) := by decide
  rw [show arm true = ({0,1,2,-3} : Keys) from rfl,
    Finset.sum_insert a,Finset.sum_insert b,Finset.sum_insert d,Finset.sum_singleton]
  simp only [zero_mul,add_zero,one_mul,neg_mul,← sub_eq_add_neg]; rfl

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
