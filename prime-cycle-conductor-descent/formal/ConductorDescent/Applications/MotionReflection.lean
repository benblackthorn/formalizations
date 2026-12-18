module

public import ConductorDescent.Applications.MotionBinary
public import ConductorDescent.Applications.OddAffine
public import ConductorDescent.Applications.PooledAdjoint

/-!
# Reflection of the second row

The row is inverted in time and conjugated. Negating the
height compensates for reversing each edge. The edge product
and displacement are then read without conjugation.
-/

public section

namespace ConductorDescent.Motion

open OddCatalog

/-- Reverse the time and the sign of the heights. -/
@[expose]
def reverse (V : Heights) : Heights := fun i => -V i⁻¹

/-- The starting point for the reversed edge. -/
@[expose]
def start (t : CyclicTime 29) : Equiv.Perm (CyclicTime 29) :=
  (Equiv.mulRight t).trans (Equiv.inv _)

theorem start_end (t i : CyclicTime 29) : start t i * t = i⁻¹ := by
  change (i * t)⁻¹ * t = i⁻¹
  rw [mul_inv, inv_mul_cancel_right]

theorem reverse_difference (V : Heights) (t i : CyclicTime 29) :
    difference (reverse V) t i = difference V t (start t i) := by
  rw [difference, difference, start_end, reverse, reverse, neg_sub_neg]
  rfl

theorem mirror_product (B : CyclicTime 29 → ℂ) (t i : CyclicTime 29) :
    Pooled.adjoint B i * star (Pooled.adjoint B (i * t)) =
      B (start t i) * star (B (start t i * t)) := by
  rw [start_end, Pooled.adjoint, Pooled.adjoint, star_star, mul_comm]
  rfl

variable {T Y : Finset (ZMod 29)} {a e : ZMod 29} {V : Heights}

theorem reverse_mask (h : oddSites V = pull (-a) e Y) :
    oddSites (recode id (reverse V)) = pull a e Y := by
  rw [recode_odd (g := id) (fun _ => rfl)]
  ext i
  have he := Finset.ext_iff.mp h (-i)
  rw [odd_mem, pull_mem, neg_mul_neg] at he
  rw [odd_mem, pull_mem, reverse, odd_neg]
  exact he

theorem reverse_signed (h : T = pull (-a) e Y) (s : ℤ) :
    reverse (signed T s) = signed (pull a e Y) (-s) := by
  funext i
  simp only [reverse, signed, h, pull_mem, toAdd_inv, neg_mul_neg]
  split <;> simp

end ConductorDescent.Motion
