module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Image
public import Mathlib.FieldTheory.Finite.Basic

public section

/-! The four-sign class step of the C22 r=2 exclusion, on literal ZMod 11 keys. A nonidentity
scalar preserving four nonzero sites must be -1. The second theorem consumes equality of the two
actual scalar images and gives the unique possible zero site. No characteristic-zero Fourier
comparison here. -/

open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- No nonidentity dilation besides negation can preserve this literal set. -/
theorem c22_fourSignClass_scalar_eq_neg_one
    (T : Finset (ZMod 11)) (hCard : T.card = 4) (hNonzero : (0 : ZMod 11) ∉ T)
    (c : ZMod 11) (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (hInvariant : T.image (fun z => c * z) = T) : c = -1 := by
  let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  let p : ZMod 11 := ∏ z ∈ T, z
  have hp : p ≠ 0 := by
    change (∏ z ∈ T, z) ≠ 0
    apply (Finset.prod_ne_zero_iff (s := T) (f := fun z : ZMod 11 => z)).2
    intro z hz hz0
    exact hNonzero (by simpa only [hz0] using hz)
  have hInj : Set.InjOn (fun z : ZMod 11 => c * z) (↑T : Set (ZMod 11)) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hc0 hxy
  have hProd : p = c ^ 4 * p := by
    calc
      p = ∏ z ∈ T.image (fun z => c * z), z := by rw [hInvariant]
      _ = ∏ z ∈ T, c * z :=
        Finset.prod_image (f := fun z : ZMod 11 => z) hInj
      _ = c ^ 4 * p := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hCard]
  have hc4 : c ^ 4 = 1 := by
    apply mul_right_cancel₀ hp
    simpa only [one_mul] using hProd.symm
  have hc10 : c ^ (10 : ℕ) = 1 := ZMod.pow_card_sub_one_eq_one hc0
  have hc2 : c ^ 2 = 1 := by
    calc
      c ^ 2 = (c ^ 4) ^ 2 * c ^ 2 := by rw [hc4, one_pow, one_mul]
      _ = c ^ (4 * 2) * c ^ 2 :=
        congrArg (fun z : ZMod 11 => z * c ^ 2) (pow_mul c 4 2).symm
      _ = c ^ (4 * 2 + 2) := (pow_add c (4 * 2) 2).symm
      _ = 1 := hc10
  have hFactor : (c - 1) * (c + 1) = 0 := by
    calc
      (c - 1) * (c + 1) = c ^ 2 - 1 := by ring
      _ = 0 := by rw [hc2, sub_self]
  rcases mul_eq_zero.mp hFactor with h | h
  · exact (hc1 (sub_eq_zero.mp h)).elim
  · exact eq_neg_of_add_eq_zero_left h

/-- The nonendpoint equal-image case allows only the midpoint.
The two images come from the separate signed Fourier coefficient comparison. -/
theorem c22_fourSignClass_two_mul_eq_one_of_signed_images_eq
    (T : Finset (ZMod 11)) (hCard : T.card = 4) (hNonzero : (0 : ZMod 11) ∉ T)
    (v : ZMod 11) (hv0 : v ≠ 0) (hv1 : v ≠ 1)
    (hImages : T.image (fun z => (1 - v) * z) = T.image (fun z => (-v) * z)) :
    (2 : ZMod 11) * v = 1 := by
  let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  have hDen : -v ≠ 0 := neg_ne_zero.mpr hv0
  let c : ZMod 11 := (-v)⁻¹ * (1 - v)
  have hRead : (-v) * c = 1 - v := mul_inv_cancel_left₀ hDen _
  have hc0 : c ≠ 0 := by
    intro hc
    have h : (1 : ZMod 11) - v = 0 := by simpa only [hc, mul_zero] using hRead.symm
    exact hv1 (sub_eq_zero.mp h).symm
  have hc1 : c ≠ 1 := by
    intro hc
    have h : -v = (1 : ZMod 11) - v := by simpa only [hc, mul_one] using hRead
    have h01 : (0 : ZMod 11) = 1 := by
      calc
        (0 : ZMod 11) = -v + v := (neg_add_cancel v).symm
        _ = 1 - v + v := congrArg (fun z : ZMod 11 => z + v) h
        _ = 1 := sub_add_cancel _ _
    exact zero_ne_one h01
  have hInv : (-v)⁻¹ * (-v) = 1 :=
    (mul_comm _ _).trans (mul_inv_cancel₀ hDen)
  have hT : T.image (fun z => c * z) = T := by
    have h := congrArg (fun S : Finset (ZMod 11) => S.image (fun z => (-v)⁻¹ * z)) hImages
    simpa only [Finset.image_image, Function.comp_def, ← mul_assoc, hInv,
      one_mul, Finset.image_id', c] using h
  have hNeg := c22_fourSignClass_scalar_eq_neg_one T hCard hNonzero c hc0 hc1 hT
  have hEnd : (-v) * (-1 : ZMod 11) = 1 - v := by simpa only [hNeg] using hRead
  calc
    (2 : ZMod 11) * v = (-v) * (-1) + v := by simp only [two_mul, mul_neg, mul_one, neg_neg]
    _ = 1 := by rw [hEnd, sub_add_cancel]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
