module

public import Cyc22DigitsLabelCentralSymbol
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.Domain

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {y z : F} {X : Keys} {c : ℂ}

private theorem fifths {x : F} (hne : c ≠ 0)
    (h : sign (y-x) = c ∧ sign (z-x) = c) :
    (x-y)^5 = (x-z)^5 := by
  have hy : y-x ≠ 0 := by
    intro e
    apply hne
    rw [← h.1,e,sign_zero]
  have hz : z-x ≠ 0 := by
    intro e
    apply hne
    rw [← h.2,e,sign_zero]
  apply (sign_iff (sub_ne_zero.mpr (sub_ne_zero.mp hy).symm)
    (sub_ne_zero.mpr (sub_ne_zero.mp hz).symm)).mp
  rw [← neg_sub y x,← neg_sub z x,sign_neg,sign_neg,h.1,h.2]

/-- Two distinct sites cannot agree with the same nonzero colour
on all three rows. Reflection forces six agreement keys. -/
theorem reflection (hx : X.card = 3) (hyz : y ≠ z) (hne : c ≠ 0)
    (h : ∀ x ∈ X, sign (y-x) = c ∧ sign (z-x) = c) : False := by
  let f : F → F := fun x => y+z-x
  have hi : Function.Injective f := by
    intro x t e
    exact sub_right_inj.mp e
  have hm (x : F) (ht : x ∈ X) :
      sign (y-f x) = -c ∧ sign (z-f x) = -c := by
    rw [show y-f x = -(z-x) by unfold f; ring,show z-f x = -(y-x) by unfold f; ring,
      sign_neg,sign_neg,(h x ht).1,(h x ht).2]
    exact ⟨rfl,rfl⟩
  have hd : Disjoint X (X.image f) := by
    apply Finset.disjoint_left.mpr
    intro i h₁ h₂
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h₂
    have he := (h _ h₁).1.symm.trans (hm t ht).1
    have hz : (2 : ℂ)*c = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he
    exact mul_ne_zero two_ne_zero hne hz
  let E := X ∪ X.image f
  have hw : E.card = 6 := by
    unfold E
    rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ hi,hx]
  let p (t : F) := (Polynomial.X - Polynomial.C t)^5
  have hp (t : F) : (p t).degree < (E.card : WithBot ℕ) := by
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    unfold p
    rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,Nat.mul_one,hw]
    exact WithBot.coe_lt_coe.mpr (by decide)
  have he : p y = p z := by
    apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq E (hp y) (hp z)
    intro x ht
    simp only [p,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    rcases Finset.mem_union.mp ht with ht|ht
    · exact fifths hne (h _ ht)
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
      exact fifths (neg_ne_zero.mpr hne) (hm _ hr)
  have h0 := congrArg (Polynomial.eval y) he
  simp only [p,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    sub_self,zero_pow (by decide : 5 ≠ 0)] at h0
  exact pow_ne_zero 5 (sub_ne_zero.mpr hyz) h0.symm

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
