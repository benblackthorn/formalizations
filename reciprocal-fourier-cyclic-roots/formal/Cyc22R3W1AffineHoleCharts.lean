module

public import Cyc22R3W1AffineQuarticTransport

public section

/-! Any three distinct literal holes, now only an unordered finset in an already formed root
polynomial, have an AP or NP chart. Normalize the two truly missing keys to 0 and 1 first. The
final canonical image concerns the hole set, not which output was absent or overlapped. The nine
fixed scalar cases are the possible third key, not a mask or rank enumeration. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Polynomial

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem c22R3W1_chart_of_zero_one_third (z : ZMod 11)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∃ u v : ZMod 11, u ≠ 0 ∧
      (({0, 1, z} : Finset (ZMod 11)).image (fun y => u * y + v) =
          c22R3W1HoleSet 0 (-1) 1 ∨
        ({0, 1, z} : Finset (ZMod 11)).image (fun y => u * y + v) =
          c22R3W1HoleSet 0 1 3) := by
  have hCases : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨
      z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 := by
    revert hz0 hz1
    exact (by decide : ∀ z : ZMod 11, z ≠ 0 → z ≠ 1 →
      z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨
        z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10) z
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hz0 rfl).elim
  · exact (hz1 rfl).elim
  · exact ⟨1, -1, by decide, Or.inl (by decide)⟩
  · exact ⟨1, 0, by decide, Or.inr (by decide)⟩
  · exact ⟨3, 0, by decide, Or.inr (by decide)⟩
  · exact ⟨2, 1, by decide, Or.inr (by decide)⟩
  · exact ⟨2, -1, by decide, Or.inl (by decide)⟩
  · exact ⟨-2, 3, by decide, Or.inr (by decide)⟩
  · exact ⟨-3, 3, by decide, Or.inr (by decide)⟩
  · exact ⟨-1, 1, by decide, Or.inr (by decide)⟩
  · exact ⟨1, 0, by decide, Or.inl (by decide)⟩

/-- Exact affine image of the original unordered set of three holes. -/
theorem c22R3W1_exists_affine_hole_chart (c mMinus mPlus : ZMod 11)
    (hcMinus : c ≠ mMinus) (hcPlus : c ≠ mPlus) (hMinusPlus : mMinus ≠ mPlus) :
    ∃ u v : ZMod 11, u ≠ 0 ∧
      ((c22R3W1HoleSet c mMinus mPlus).image (fun y => u * y + v) =
          c22R3W1HoleSet 0 (-1) 1 ∨
        (c22R3W1HoleSet c mMinus mPlus).image (fun y => u * y + v) =
          c22R3W1HoleSet 0 1 3) := by
  let d := mPlus - mMinus
  let z := d⁻¹ * (c - mMinus)
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hMinusPlus)
  have hdInv : d⁻¹ ≠ 0 := inv_ne_zero hd
  have hInv : d⁻¹ * d = 1 := (mul_comm _ _).trans (mul_inv_cancel₀ hd)
  have hz0 : z ≠ 0 := mul_ne_zero hdInv (sub_ne_zero.mpr hcMinus)
  have hz1 : z ≠ 1 := by
    intro hz
    have hEq : d⁻¹ * (c - mMinus) = d⁻¹ * d := hz.trans hInv.symm
    have hDiff : c - mMinus = d := mul_left_cancel₀ hdInv hEq
    apply hcPlus
    calc
      _ = c - mMinus + mMinus := (sub_add_cancel _ _).symm
      _ = d + mMinus := congrArg (fun t : ZMod 11 => t + mMinus) hDiff
      _ = _ := sub_add_cancel _ _
  have hBase : (c22R3W1HoleSet c mMinus mPlus).image (fun y => d⁻¹ * (y - mMinus)) =
      ({0, 1, z} : Finset (ZMod 11)) := by
    have hAtPlus : d⁻¹ * (mPlus - mMinus) = 1 := hInv
    simp only [c22R3W1HoleSet, Finset.image_insert, Finset.image_singleton,
      sub_self, mul_zero, hAtPlus]
    change ({z, 0, 1} : Finset (ZMod 11)) = {0, 1, z}
    ext y
    simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm, or_comm]
  obtain ⟨u, v, hu, hChart⟩ := c22R3W1_chart_of_zero_one_third z hz0 hz1
  let uStar := u * d⁻¹
  let vStar := v - uStar * mMinus
  have huStar : uStar ≠ 0 := mul_ne_zero hu hdInv
  have hMap : (c22R3W1HoleSet c mMinus mPlus).image (fun y => uStar * y + vStar) =
      ({0, 1, z} : Finset (ZMod 11)).image (fun y => u * y + v) := by
    rw [← hBase, Finset.image_image]
    apply congrArg (fun f : ZMod 11 → ZMod 11 => (c22R3W1HoleSet c mMinus mPlus).image f)
    funext y
    change uStar * y + vStar = u * (d⁻¹ * (y - mMinus)) + v
    dsimp only [uStar, vStar]
    ring
  refine ⟨uStar, vStar, huStar, ?_⟩
  exact hChart.imp (fun h => hMap.trans h) (fun h => hMap.trans h)

/-- Polynomial, not just mask, readback in either supplied fixed chart. -/
theorem c22R3W1_exists_normalized_root_chart (c mMinus mPlus : ZMod 11)
    (hcMinus : c ≠ mMinus) (hcPlus : c ≠ mPlus) (hMinusPlus : mMinus ≠ mPlus) :
    ∃ u v : ZMod 11, u ≠ 0 ∧
      let N := C (u ^ 8) * (c22R3W1NonoverlapRootPolynomial c mMinus mPlus).comp
        (c22R3W1AffinePullback u v)
      N = c22R3W1NonoverlapRootPolynomial 0 (-1) 1 ∨
        N = c22R3W1NonoverlapRootPolynomial 0 1 3 := by
  obtain ⟨u, v, hu, hChart⟩ := c22R3W1_exists_affine_hole_chart c mMinus mPlus
    hcMinus hcPlus hMinusPlus
  refine ⟨u, v, hu, ?_⟩
  have hNorm := c22R3W1_affine_normalized_rootPolynomial c mMinus mPlus u v
    hcMinus hcPlus hMinusPlus hu
  rcases hChart with h | h
  · left
    rw [h] at hNorm
    exact hNorm
  · right
    rw [h] at hNorm
    exact hNorm

/-- Transport a supplied square presentation, but do not assume or
reconstruct its sign-class or ramified-normalization origin. -/
theorem c22R3W1_exists_normalized_affine_square (c mMinus mPlus a b g d k : ZMod 11)
    (hcMinus : c ≠ mMinus) (hcPlus : c ≠ mPlus) (hMinusPlus : mMinus ≠ mPlus)
    (hSquare : c22R3W1NonoverlapRootPolynomial c mMinus mPlus =
      (c22R3W1MonicQuartic a b g d) ^ 2 - C k) :
    ∃ u v : ZMod 11, u ≠ 0 ∧
      let N := C (u ^ 8) * (c22R3W1NonoverlapRootPolynomial c mMinus mPlus).comp
        (c22R3W1AffinePullback u v)
      (N = c22R3W1NonoverlapRootPolynomial 0 (-1) 1 ∨
        N = c22R3W1NonoverlapRootPolynomial 0 1 3) ∧
      N = (c22R3W1AffineMonicQuartic u v a b g d) ^ 2 - C (u ^ 8 * k) := by
  obtain ⟨u, v, hu, hChart⟩ := c22R3W1_exists_normalized_root_chart c mMinus mPlus
    hcMinus hcPlus hMinusPlus
  exact ⟨u, v, hu, hChart,
    c22R3W1_affine_normalized_square _ u v a b g d k hu hSquare⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
