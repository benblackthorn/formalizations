module

public import Cyc22R3W1QuarticDenominator
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Image

public section

/-! Affine transport of the root polynomial after the three holes have been formed. A literal
map y ↦ u*y+v takes each root to its image. The degree-eight polynomial is normalized by C(u^8),
and its monic quartic by C(u^4), with pullback variable C(u⁻¹)·(X−C v). No physical hole changes
role, no sign at the overlap and no chart selection in this file. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Polynomial

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Linear polynomial undoing translation and dilation of the residue variable. -/
@[expose] def c22R3W1AffinePullback (u v : ZMod 11) : Polynomial (ZMod 11) :=
  C (u⁻¹) * (X - C v)

private def c22R3W1AffineEquiv (u v : ZMod 11) (hu : u ≠ 0) : ZMod 11 ≃ ZMod 11 where
  toFun y := u * y + v
  invFun y := u⁻¹ * (y - v)
  left_inv y := by
    have hInv : u⁻¹ * u = 1 := (mul_comm _ _).trans (mul_inv_cancel₀ hu)
    change u⁻¹ * (u * y + v - v) = y
    rw [show u * y + v - v = u * y by ring, ← mul_assoc, hInv, one_mul]
  right_inv y := by
    change u * (u⁻¹ * (y - v)) + v = y
    rw [mul_inv_cancel_left₀ hu, sub_add_cancel]

private theorem c22R3W1_image_compl_eq (e : ZMod 11 ≃ ZMod 11) (H : Finset (ZMod 11)) :
    (Hᶜ).image e = (H.image e)ᶜ := by
  apply Finset.ext
  intro z
  have hMem (S : Finset (ZMod 11)) : z ∈ S.image e ↔ e.symm z ∈ S := by
    constructor
    · intro hz
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hz
      have hY : y = e.symm z := by
        simpa only [Equiv.symm_apply_apply] using congrArg e.symm he
      exact hY ▸ hy
    · intro hz
      exact Finset.mem_image.mpr ⟨e.symm z, hz, e.apply_symm_apply z⟩
  simp only [hMem, Finset.mem_compl]

private theorem c22R3W1_mul_affinePullback (u v : ZMod 11) (hu : u ≠ 0) :
    C u * c22R3W1AffinePullback u v = (X : Polynomial (ZMod 11)) - C v := by
  rw [c22R3W1AffinePullback, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]

private theorem c22R3W1_affine_linear (u v : ZMod 11) (hu : u ≠ 0) (z : ZMod 11) :
    X - C (u * z + v) = C u *
      (X - C z).comp (c22R3W1AffinePullback u v) := by
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub,
    c22R3W1_mul_affinePullback u v hu, map_add, map_mul]; ring

private theorem c22R3W1_affine_rootProduct (u v : ZMod 11) (hu : u ≠ 0)
    (S : Finset (ZMod 11)) :
    (∏ z ∈ S.image (fun y => u * y + v), ((X : Polynomial (ZMod 11)) - C z)) =
      C (u ^ S.card) *
        (∏ z ∈ S, (X - C z)).comp (c22R3W1AffinePullback u v) := by
  have hInj : Function.Injective (fun y : ZMod 11 => u * y + v) :=
    (c22R3W1AffineEquiv u v hu).injective
  calc
    _ = ∏ z ∈ S, (X - C (u * z + v)) :=
      Finset.prod_image (f := fun z : ZMod 11 => (X : Polynomial (ZMod 11)) - C z) hInj.injOn
    _ = ∏ z ∈ S, C u * (X - C z).comp (c22R3W1AffinePullback u v) :=
      Finset.prod_congr rfl (fun z _ => c22R3W1_affine_linear u v hu z)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, map_pow, Polynomial.prod_comp]

/-- This identity first pushes the entire unordered hole finset.
No distinction between the three roles is used at this polynomial stage. -/
theorem c22R3W1_affine_normalized_rootPolynomial (c mMinus mPlus u v : ZMod 11)
    (hcMinus : c ≠ mMinus) (hcPlus : c ≠ mPlus) (hMinusPlus : mMinus ≠ mPlus)
    (hu : u ≠ 0) :
    C (u ^ 8) * (c22R3W1NonoverlapRootPolynomial c mMinus mPlus).comp
        (c22R3W1AffinePullback u v) =
      ∏ z ∈ ((c22R3W1HoleSet c mMinus mPlus).image (fun y => u * y + v))ᶜ, (X - C z) := by
  let H := c22R3W1HoleSet c mMinus mPlus
  let e := c22R3W1AffineEquiv u v hu
  have hMap : (Hᶜ).image (fun y => u * y + v) =
      (H.image (fun y => u * y + v))ᶜ := c22R3W1_image_compl_eq e H
  have hCard : (Hᶜ).card = 8 := by
    have h := (c22R3W1_nonoverlapRootPolynomial_monic_degree c mMinus mPlus
      hcMinus hcPlus hMinusPlus).2
    unfold c22R3W1NonoverlapRootPolynomial at h
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card] at h
    exact h
  change C (u ^ 8) * (∏ z ∈ Hᶜ, (X - C z)).comp (c22R3W1AffinePullback u v) =
    ∏ z ∈ (H.image (fun y => u * y + v))ᶜ, (X - C z)
  rw [← hMap, c22R3W1_affine_rootProduct u v hu, hCard]

/-- Monic quartic after affine transport of its roots. -/
@[expose] def c22R3W1AffineMonicQuartic (u v a b c d : ZMod 11) : Polynomial (ZMod 11) :=
  c22R3W1MonicQuartic
    (u * a - 4 * v)
    (u ^ 2 * b - 3 * u * a * v + 6 * v ^ 2)
    (u ^ 3 * c - 2 * u ^ 2 * b * v + 3 * u * a * v ^ 2 - 4 * v ^ 3)
    (u ^ 4 * d - u ^ 3 * c * v + u ^ 2 * b * v ^ 2 - u * a * v ^ 3 + v ^ 4)

theorem c22R3W1_affine_normalized_monicQuartic (u v a b c d : ZMod 11) (hu : u ≠ 0) :
    C (u ^ 4) * (c22R3W1MonicQuartic a b c d).comp (c22R3W1AffinePullback u v) =
      c22R3W1AffineMonicQuartic u v a b c d := by
  let L := c22R3W1AffinePullback u v
  change C (u ^ 4) * (c22R3W1MonicQuartic a b c d).comp L = _
  calc
    _ = (C u * L) ^ 4 + C (u * a) * (C u * L) ^ 3 +
        C (u ^ 2 * b) * (C u * L) ^ 2 + C (u ^ 3 * c) * (C u * L) + C (u ^ 4 * d) := by
      simp only [c22R3W1MonicQuartic, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, map_mul, map_pow]; ring
    _ = _ := by
      have hL : C u * L = X - C v := c22R3W1_mul_affinePullback u v hu
      rw [hL]
      simp only [c22R3W1AffineMonicQuartic, c22R3W1MonicQuartic, map_add, map_sub, map_mul,
        map_pow, Polynomial.C_ofNat]; ring

/-- The constant follows the degree-eight normalization; the monic
quartic uses the degree-four normalization, with the identical variable. -/
theorem c22R3W1_affine_normalized_square (P : Polynomial (ZMod 11))
    (u v a b c d k : ZMod 11) (hu : u ≠ 0)
    (h : P = (c22R3W1MonicQuartic a b c d) ^ 2 - C k) :
    C (u ^ 8) * P.comp (c22R3W1AffinePullback u v) =
      (c22R3W1AffineMonicQuartic u v a b c d) ^ 2 - C (u ^ 8 * k) := by
  calc
    _ = (C (u ^ 4) * (c22R3W1MonicQuartic a b c d).comp (c22R3W1AffinePullback u v)) ^ 2 -
        C (u ^ 8 * k) := by
      rw [h]
      simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.C_comp,
        map_pow, map_mul]; ring
    _ = _ := by rw [c22R3W1_affine_normalized_monicQuartic u v a b c d hu]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
