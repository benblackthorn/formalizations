module

public import ConductorDescent.Applications.OddAffine
public import ConductorDescent.Applications.MotionBinary
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Reading a motion in new time coordinates

Both rows use the same dilation. Independent shifts can then
be removed without changing the lag map. A reversed second
row will be handled separately.
-/

public section

namespace ConductorDescent.Motion

open OddCatalog

/-- Read the preimage row at the inverse affine coordinate. -/
@[expose]
def axis {a : ZMod 29} (ha : a ≠ 0) (b : ZMod 29) : Equiv.Perm (CyclicTime 29) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact Multiplicative.toAdd.trans (((Equiv.addRight (-b)).trans
    (Equiv.mulLeft₀ a ha).symm).trans Multiplicative.ofAdd)

variable {a b : ZMod 29} {S X : Finset (ZMod 29)} {U : Heights}

theorem axis_eq (ha : a ≠ 0) (b : ZMod 29) (i : CyclicTime 29) :
    a * (axis ha b i).toAdd + b = i.toAdd := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  let f := Equiv.mulLeft₀ a ha
  change f (f.symm (i.toAdd + -b)) + b = i.toAdd
  rw [Equiv.apply_symm_apply, neg_add_cancel_right]

theorem axis_mul (ha : a ≠ 0) (b : ZMod 29) (i t : CyclicTime 29) :
    axis ha b (i * t) = axis ha b i * axis ha 0 t := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  apply Multiplicative.toAdd.injective
  apply mul_left_cancel₀ ha
  apply add_right_cancel (b := b)
  rw [axis_eq, toAdd_mul, toAdd_mul, mul_add, add_right_comm _ _ b, axis_eq]
  have h := axis_eq ha 0 t
  rw [add_zero] at h
  rw [h]

theorem axis_ne (ha : a ≠ 0) {t : CyclicTime 29} (ht : t ≠ 1) : axis ha 0 t ≠ 1 := by
  intro he
  have hx := axis_eq ha 0 t
  rw [he, toAdd_one, mul_zero, zero_add] at hx
  exact ht (Multiplicative.toAdd.injective hx.symm)

theorem axis_mask (ha : a ≠ 0) (h : oddSites U = pull a b X) :
    oddSites (U ∘ axis ha b) = X := by
  ext i
  have hx := Finset.ext_iff.mp h (axis ha b (Multiplicative.ofAdd i)).toAdd
  rw [odd_mem, pull_mem, axis_eq] at hx
  rw [odd_mem]
  exact hx

theorem axis_signed (ha : a ≠ 0) (h : S = pull a b X) (s : ℤ) :
    signed S s ∘ axis ha b = signed X s := by
  funext i
  simp only [Function.comp_apply, h, signed, pull_mem, axis_eq]

end ConductorDescent.Motion
