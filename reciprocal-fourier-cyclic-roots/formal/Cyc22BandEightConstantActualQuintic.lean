module

public import Cyc22BandEightConstantQuinticTerminal
import Cyc22BandEightConstantLowerRowCoordinates
import Mathlib.Algebra.BigOperators.Fin

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve (opp)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.DoubleIndex
  (Pairs)
attribute [local instance] primeFact
attribute [local irreducible] rows

/-- A temporary listing of the actual omission set, never a substitute set. -/
structure OmittedFive (Z : Finset K) where
  /-- Bijection indexing the omitted residues by five positions. -/
  listing : Fin 5 ≃ ↥Z

/-- Sum of the omitted residues divided by five. -/
@[expose] def omittedCenter (Z : Finset K) : K := (∑ z ∈ Z, z)/5

/-- Displacement of a listed omission from the mean. -/
@[expose] def OmittedFive.t {Z : Finset K} (w : OmittedFive Z) (i : Fin 5) : K :=
  (w.listing i).val - omittedCenter Z

/-- Second power sum of the five centered omissions. -/
@[expose] def OmittedFive.p2 {Z : Finset K} (w : OmittedFive Z) : K :=
  ∑ i, (w.t i)^2

/-- Third power sum of the five centered omissions. -/
@[expose] def OmittedFive.p3 {Z : Finset K} (w : OmittedFive Z) : K :=
  ∑ i, (w.t i)^3

/-- Second elementary symmetric function of the five centered omissions. -/
@[expose] def OmittedFive.e2 {Z : Finset K} (w : OmittedFive Z) : K :=
  w.t 0*w.t 1 + w.t 0*w.t 2 + w.t 1*w.t 2 + w.t 0*w.t 3 + w.t 1*w.t 3 + w.t 2*w.t 3 +
    w.t 0*w.t 4 + w.t 1*w.t 4 + w.t 2*w.t 4 + w.t 3*w.t 4

/-- Third elementary symmetric function of the five centered omissions. -/
@[expose] def OmittedFive.e3 {Z : Finset K} (w : OmittedFive Z) : K :=
  w.t 0*w.t 1*w.t 2 + w.t 0*w.t 1*w.t 3 + w.t 0*w.t 2*w.t 3 + w.t 1*w.t 2*w.t 3 +
    w.t 0*w.t 1*w.t 4 + w.t 0*w.t 2*w.t 4 + w.t 1*w.t 2*w.t 4 + w.t 0*w.t 3*w.t 4 +
    w.t 1*w.t 3*w.t 4 + w.t 2*w.t 3*w.t 4

/-- Fourth elementary symmetric function of the five centered omissions. -/
@[expose] def OmittedFive.e4 {Z : Finset K} (w : OmittedFive Z) : K :=
  w.t 0*w.t 1*w.t 2*w.t 3 + w.t 0*w.t 1*w.t 2*w.t 4 + w.t 0*w.t 1*w.t 3*w.t 4 +
    w.t 0*w.t 2*w.t 3*w.t 4 + w.t 1*w.t 2*w.t 3*w.t 4

/-- Product of all five centered omissions. -/
@[expose] def OmittedFive.e5 {Z : Finset K} (w : OmittedFive Z) : K :=
  ∏ i, w.t i

theorem OmittedFive.sum_zero {Z : Finset K} (w : OmittedFive Z) (hZ : Z.card = 5) :
    (∑ i, w.t i) = 0 := by
  calc
    _ = ∑ z : ↥Z, (z.val - omittedCenter Z) := w.listing.sum_comp _
    _ = ∑ z ∈ Z, (z - omittedCenter Z) := Finset.sum_coe_sort Z (fun z => z - omittedCenter Z)
    _ = 0 := centered_omission_sum Z hZ

theorem OmittedFive.newton_three {Z : Finset K} (w : OmittedFive Z) (hZ : Z.card = 5) :
    w.p3 = 3*w.e3 := by
  have h := w.sum_zero hZ
  simp only [Fin.sum_univ_five] at h
  simp only [OmittedFive.p3, OmittedFive.e3, Fin.sum_univ_five]
  linear_combination
    ((w.t 0+w.t 1+w.t 2+w.t 3+w.t 4)^2-
      3*(w.t 0*w.t 1+w.t 0*w.t 2+w.t 1*w.t 2+w.t 0*w.t 3+w.t 1*w.t 3+
        w.t 2*w.t 3+w.t 0*w.t 4+w.t 1*w.t 4+w.t 2*w.t 4+w.t 3*w.t 4))*h

/-- Product factored over the actual centered omitted keys. The last coefficient
is exactly the product of these same five values, not a free root parameter. -/
theorem OmittedFive.expand {Z : Finset K} (w : OmittedFive Z) (hZ : Z.card = 5) (x : K) :
    (∏ z ∈ Z, (x-(z-omittedCenter Z))) =
      x^5 + w.e2*x^3-w.e3*x^2+w.e4*x-w.e5 := by
  have h := w.sum_zero hZ
  simp only [Fin.sum_univ_five] at h
  calc
    _ = ∏ z : ↥Z, (x-(z.val-omittedCenter Z)) := (Finset.prod_coe_sort _ _).symm
    _ = ∏ i, (x-w.t i) := (w.listing.prod_comp _).symm
    _ = _ := by
      simp only [OmittedFive.e2, OmittedFive.e3, OmittedFive.e4, OmittedFive.e5,
        Fin.prod_univ_five]
      linear_combination -(x^4)*h

theorem OmittedFive.actual_quintic_guard {Z : Finset K}
    (w : OmittedFive Z) (hZ : Z.card = 5) (delta y : K)
    (ha : w.e2 = delta^2-y^2) (h2 : w.p2 = 2*(y^2-delta^2))
    (h3 : 3*w.p3 = 2*delta*w.p2)
    (h4 : w.e4 = (delta^2-y^2)*(7*delta^2-5*y^2)) :
    ∀ z ∈ Z, (z-omittedCenter Z)^5 + (delta^2-y^2) *
      ((z-omittedCenter Z)^3-2*delta*(z-omittedCenter Z)^2+
        (7*delta^2-5*y^2)*(z-omittedCenter Z)) = w.e5 := by
  have hc : w.e3 = 2*delta*(delta^2-y^2) := by
    have h := h3
    rw [w.newton_three hZ,h2] at h
    have id9 : (9 : K)*w.e3 = (9 : K)*(2*delta*(delta^2-y^2)) := by
      calc
        _ = 3*(3*w.e3) := by ring
        _ = 2*delta*(2*(y^2-delta^2)) := h
        _ = (-4 : K)*delta*(delta^2-y^2) := by ring
        _ = _ := by rw [show (-4 : K) = 18 by decide]; ring
    exact mul_left_cancel₀ (by decide : (9 : K) ≠ 0) id9
  intro z hz
  let x := z-omittedCenter Z
  have zero : (∏ a ∈ Z, (x-(a-omittedCenter Z))) = 0 := by
    apply Finset.prod_eq_zero hz
    exact sub_self _
  have e := w.expand hZ x
  rw [zero,ha,hc,h4] at e
  change x^5+(delta^2-y^2)*(x^3-2*delta*x^2+(7*delta^2-5*y^2)*x) = w.e5
  linear_combination -e

/-- Literal row receiver from the exact certified grade identities and actual
omission-key finite set, without rerunning determinant/series arguments. -/
theorem original_rows_of_actual_grades {U : Shore} (a : Fin 2) (p : Pairs)
    (w : OmittedFive (keys U a)ᶜ) (delta y : K) (hy : y ≠ 0)
    (hm : keys U (opp a) = p.val)
    (hp : p.val = {omittedCenter (keys U a)ᶜ+delta-y,omittedCenter (keys U a)ᶜ+delta+y})
    (hZ : ((keys U a)ᶜ).card = 5)
    (ha : w.e2 = delta^2-y^2) (h2 : w.p2 = 2*(y^2-delta^2))
    (h3 : 3*w.p3 = 2*delta*w.p2)
    (h4 : w.e4 = (delta^2-y^2)*(7*delta^2-5*y^2)) :
    U ∈ rows :=
  original_rows_of_original_quintic a p (omittedCenter (keys U a)ᶜ) y delta w.e5 hy
    hm hp hZ (w.actual_quintic_guard hZ delta y ha h2 h3 h4)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

end
