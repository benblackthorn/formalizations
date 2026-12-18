module

public import ConductorDescent.Applications.TimeCharacter
public import ConductorDescent.Statements.ResidueWords
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Character evaluation of time convolutions over the field of five elements
-/

public section

namespace ConductorDescent.Motion

open BinaryOverlap

/-- Ordinary convolution on the cyclic time group. -/
@[expose]
def convolution (u v : ResidueWord) : ResidueWord :=
  fun t => ∑ i, u i * v (i⁻¹ * t)

/-- Time reversal. -/
@[expose]
def backward (u : ResidueWord) : ResidueWord := fun i => u i⁻¹

variable {K : Type*} [Field K] [CharP K 5] {ω : K}

/-- Character evaluation at the frequency j. -/
@[expose]
def hat (ω : K) (j : ZMod 29) (u : ResidueWord) : K :=
  ∑ i, ZMod.castHom (dvd_refl 5) K (u i) * χ ω (j * i.toAdd)

theorem hat_sub (ω : K) (j : ZMod 29) (u v : ResidueWord) :
    hat ω j (u - v) = hat ω j u - hat ω j v := by
  simp only [hat, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem hat_backward (ω : K) (j : ZMod 29) (u : ResidueWord) :
    hat ω j (backward u) = hat ω (-j) u := by
  let f := ZMod.castHom (dvd_refl 5) K
  unfold hat
  rw [← Equiv.sum_comp (Equiv.inv (CyclicTime 29))
    (fun i => f (backward u i) * χ ω (j * i.toAdd))]
  simp only [f, backward, Equiv.inv_apply, inv_inv, toAdd_inv, mul_neg, neg_mul]

theorem hat_product (hω : IsPrimitiveRoot ω 29) (j : ZMod 29) (u v : ResidueWord) :
    hat ω j (convolution u v) = hat ω j u * hat ω j v := by
  let f := ZMod.castHom (dvd_refl 5) K
  simp only [hat, convolution, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft i)
    (fun t => f (u i) * f (v (i⁻¹ * t)) * χ ω (j * t.toAdd)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [f, Equiv.coe_mulLeft, inv_mul_cancel_left, toAdd_mul, mul_add, char_add hω]
  ac_rfl

end ConductorDescent.Motion
