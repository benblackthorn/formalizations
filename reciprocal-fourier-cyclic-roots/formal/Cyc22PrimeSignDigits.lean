module

public import Cyc22PrimeSignPolynomial
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C22PrimeNewton

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton

noncomputable section

attribute [local instance] primeFact

/-- Disjoint five-element sign classes with zero excluded from the positive class. -/
structure BalancedSigns (P N : Finset F) : Prop where
  pos : P.card = 5
  neg : N.card = 5
  apart : Disjoint P N
  nz : (0 : F) ∉ P

/-- Difference of the two monomial sums for the signed residue classes. -/
@[expose] def signedWord (P N : Finset F) (t : F) : Polynomial ℤ :=
  digitWord P t - digitWord N t

/-- Difference of power sums of the root over the two scaled sign classes. -/
@[expose] def spectrum (w : ℂ) (P N : Finset F) (t : F) : ℂ :=
  (∑ u ∈ P, w ^ (u*t).val) - ∑ u ∈ N, w ^ (u*t).val

theorem signed_eq {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {P N : Finset F} {t v : F} (h : spectrum w P N t = spectrum w P N v) :
    signedWord P N t = signedWord P N v := by
  have hb (x : F) : (signedWord P N x).natDegree ≤ 10 :=
    (Polynomial.natDegree_sub_le (digitWord P x) (digitWord N x)).trans
      (max_le (digit_degree P x) (digit_degree N x))
  apply sub_eq_zero.mp
  apply zero_of_two_values hw ((Polynomial.natDegree_sub_le _ _).trans
    (max_le (hb t) (hb v)))
  · rw [map_sub]
    exact sub_eq_zero.mpr (by simpa only [signedWord,map_sub,digit_eval,spectrum] using h)
  · simp [signedWord,digit_eval]

/-- Image of a residue set under multiplication by a scalar. -/
@[expose] def pushed (P : Finset F) (t : F) := P.image (fun u => u*t)

theorem digit_coeff (P : Finset F) {t : F} (ht : t ≠ 0) (i : F) :
    (digitWord P t).coeff i.val = if i ∈ pushed P t then 1 else 0 := by
  have hi : Function.Injective (fun u : F => u*t) := by
    intro u v h
    exact mul_right_cancel₀ ht h
  have he : digitWord P t = ∑ x ∈ pushed P t, (Polynomial.X : Polynomial ℤ)^x.val := by
    rw [pushed,Finset.sum_image hi.injOn]; rfl
  rw [he,Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_X_pow,(ZMod.val_injective 11).eq_iff]

theorem pos_iff {P N : Finset F} (b : BalancedSigns P N) {t : F} (ht : t ≠ 0)
    (i : F) : (signedWord P N t).coeff i.val = 1 ↔ i ∈ pushed P t := by
  rw [signedWord,Polynomial.coeff_sub,digit_coeff P ht,digit_coeff N ht]
  by_cases h : i ∈ pushed P t
  · have hn : i ∉ pushed N t := by
      intro hk
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp h
      obtain ⟨v,hv,hf⟩ := Finset.mem_image.mp hk
      have huv : u = v := mul_right_cancel₀ ht (he.trans hf.symm)
      exact Finset.disjoint_left.mp b.apart hu (huv.symm ▸ hv)
    simp [h,hn]
  · by_cases hn : i ∈ pushed N t <;> simp [h,hn]

end

end Legendre.Kary.Signed.C22PrimeNewton
