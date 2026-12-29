module

public import Cyc22DigitsLabelCentralFlatQuadSevenRowRead

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming change_same → zero_affine

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

/-- Inverse affine transport of a set by removing a shift and dividing by a scale. -/
abbrev unplace (x a : F) (X : Keys) := changeKeys (-(a⁻¹*x)) a⁻¹ X

theorem put_back (x : F) (ha : a ≠ 0) (X : Keys) :
    changeKeys x a (unplace x a X) = X := by
  have he : a * (a⁻¹*x) = x := by rw [← mul_assoc,mul_inv_cancel₀ ha,one_mul]
  rw [unplace,compose_keys,mul_neg,he,add_neg_cancel,mul_inv_cancel₀ ha,zero_affine]

theorem take_out (x : F) (ha : a ≠ 0) (X : Keys) :
    unplace x a (changeKeys x a X) = X := by
  rw [unplace,compose_keys,neg_add_cancel,inv_mul_cancel₀ ha,zero_affine]

theorem average_at (hy : Y.card = 4) (x : F) (ha : a ≠ 0) :
    average (unplace x a Y) = a⁻¹ * (average Y - x) := by
  have h := move_mid (-(a⁻¹*x)) (inv_ne_zero ha) (card_unit hy)
  change mid (changeKeys (-(a⁻¹*x)) a⁻¹ Y) = a⁻¹ * (mid Y - x)
  rw [h]
  ring

theorem allowed_full : a ∈ allowed true ↔ a ≠ 0 := by
  simp [allowed]

theorem root_half : ∀ z : F, z ≠ 0 → ∃ a ∈ allowed false,
    (a⁻¹)^2*z = 1 ∨ (a⁻¹)^2*z = 2 := by decide +kernel

/-- Requirement that the centered second moment be one or two. -/
abbrev radial (Y : Keys) := (dataAt Y).q = 1 ∨ (dataAt Y).q = 2

/-- Compatible scale according to the second set mean and the first set moment. -/
abbrev ModeFits (Y T : Keys) (a : F) :=
  (average T = 0 ∧ radial Y ∧ a ∈ allowed false) ∨
    (average T = 1 ∧ a ∈ allowed true)

/-- Common center and square class, or ordered difference of means.
There is no second multiplier after that difference is fixed. -/
theorem row_slope (hy : Y.card = 4) (ht : T.card = 4) :
    ∃ x a : F, a ≠ 0 ∧ average (unplace x a Y) = 0 ∧
      ModeFits (unplace x a Y) (unplace x a T) a := by
  by_cases h : average T - average Y = 0
  · obtain ⟨a,ha,hq⟩ := root_half _ (row_read hy).1.1
    have hn := allowed_unit ha
    refine ⟨average Y,a,hn,?_,.inl ⟨?_,?_,ha⟩⟩
    · rw [average_at hy _ hn,sub_self,mul_zero]
    · rw [average_at ht _ hn,h,mul_zero]
    unfold radial unplace
    rw [moved_data hy _ (inv_ne_zero hn)]
    exact hq
  refine ⟨average Y,average T - average Y,h,?_,.inr ⟨?_,allowed_full.mpr h⟩⟩
  · rw [average_at hy _ h,sub_self,mul_zero]
  rw [average_at ht _ h,inv_mul_cancel₀ h]

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
