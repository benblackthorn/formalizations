module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Cross-correlations in characteristic five

All time variables act on the right. Swapping the two words reverses
the lag. Reflecting both words in the same centre has the same effect.
-/

public section

namespace ConductorDescent

variable {G : Type*} [Fintype G]

/-- Indicator of the sites bearing one digit, as a function into the field. -/
@[expose]
def mask (u : G → ZMod 5) (d : ZMod 5) : G → ZMod 5 :=
  fun x => if u x = d then 1 else 0

/-- The mass of a mask is its cardinality modulo five. -/
theorem sum_mask (u : G → ZMod 5) (d : ZMod 5) :
    ∑ x, mask u d x = ((Finset.univ.filter fun x => u x = d).card : ZMod 5) := by
  simp only [mask, Finset.sum_boole]

variable [Group G]

/-- The cross-correlation of two residue words at a right lag. -/
@[expose]
def cross (u v : G → ZMod 5) (t : G) : ZMod 5 := ∑ x, u x * v (x * t)

/-- Reversing the lag swaps the two words. -/
theorem cross_inv (u v : G → ZMod 5) (t : G) : cross u v t⁻¹ = cross v u t := by
  unfold cross
  rw [← Equiv.sum_comp (Equiv.mulRight t) (fun x => u x * v (x * t⁻¹))]
  simp only [Equiv.coe_mulRight, mul_inv_cancel_right]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A difference of words in the second slot gives the same difference of
their cross-correlations. -/
theorem cross_sub_right (u v w : G → ZMod 5) (t : G) :
    cross u (v - w) t = cross u v t - cross u w t := by
  simp only [cross, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The skew part of a cross-correlation. -/
@[expose]
def skew (u v : G → ZMod 5) (t : G) : ZMod 5 := cross u v t - cross v u t

/-- The skew is additive in its second slot. -/
theorem skew_sub_right (u v w : G → ZMod 5) (t : G) :
    skew u (v - w) t = skew u v t - skew u w t := by
  rw [skew, cross_sub_right, ← cross_inv u (v - w), cross_sub_right, cross_inv, cross_inv,
    sub_sub_sub_comm]
  rfl

/-- Reflect a word about a translated origin. -/
@[expose]
def reflected (s : G) (u : G → ZMod 5) : G → ZMod 5 := fun x => u (s * x⁻¹)

section

variable {X : Type*} [CommGroup X]

/-- Reflecting both words in the same centre swaps their roles. -/
theorem cross_reflected [Fintype X] (s : X) (u v : X → ZMod 5) (t : X) :
    cross (reflected s u) (reflected s v) t = cross v u t := by
  rw [← cross_inv u v]
  let f := (Equiv.inv X).trans (Equiv.mulLeft s)
  apply Fintype.sum_equiv f
  intro x
  change u (s * x⁻¹) * v (s * (x * t)⁻¹) = u (s * x⁻¹) * v (s * x⁻¹ * t⁻¹)
  rw [mul_inv_rev, mul_comm t⁻¹, mul_assoc]

end

end ConductorDescent
