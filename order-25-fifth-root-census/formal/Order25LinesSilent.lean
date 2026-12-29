module

public import Order25CycleSpread
public import Order25LinesSpin
public import Order25LinesFixedFibre
import Order25LinesEquivariant
import Mathlib.Algebra.Field.ZMod

/-! Show that fixed gauge data inducing zero phase change have the form lineData and that a
nonzero parameter forces Extra. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical
open Order25.RowIncidence.Geometry (Labels W Data shear read)

namespace Spin

/-- Fixed gauge parameters that induce the zero phase change. -/
abbrev Null (c : Spin) (L : Labels) := Silent (c.gears L) (shear (read L))

/-- All nonzero fibres share one direction whose output scale cancels the fibre scale. -/
@[expose]
def Extra (c : Spin) (L : Labels) : Prop :=
  (∀ k : F, k ≠ 0 → L k = L 1) ∧ c.q.val * (L 1).val (c.r 1) = 1

-- Use the cycle chart's projection of a normalized line into W.
open Order25.RowIncidence.Geometry.Cycles renaming v → rayW

/-- Gauge data with first function zero, second b times the direction at one and scalars kb. -/
@[expose]
def lineData (L : Labels) (b : F) : Data :=
  ((0,b • rayW (L 1)),fun k => k*b)

theorem gain_origin (c : Spin) (L : Labels) : c.gain L 0 ≠ 1 := by
  unfold gain key
  rw [mul_zero]
  intro e
  exact c.moved ((L 0).val.injective (e.trans (L 0).property.2.symm))

theorem silent_at (c : Spin) (L : Labels) (a : c.Null L) (k s : F) :
    a.val.1.1.val s + k*a.val.1.2.val s = a.val.2 k * (L k).val s := by
  have h := congrArg (fun d : F → W => (d k).val s) a.property.2
  change (shear (read L) a.val k).val s = 0 at h
  rw [shear_at] at h
  exact sub_eq_zero.mp h

theorem silent_factor (c : Spin) (L : Labels) (a : c.Null L) :
    a.val = lineData L (a.val.1.2.val 1) := by
  have h0 : a.val.2 0 = 0 := by
    have h := congrArg (fun x : Data => x.2 0) a.property.1
    change c.gain L 0 * a.val.2 (c.q.val*0) = a.val.2 0 at h
    rw [mul_zero] at h
    by_contra hn
    exact c.gain_origin L (mul_right_cancel₀ hn (h.trans (one_mul _).symm))
  have f (s : F) : a.val.1.1.val s = 0 := by
    simpa only [zero_mul,add_zero,h0] using c.silent_at L a 0 s
  have u (k : F) : a.val.2 k = k * a.val.1.2.val 1 := by
    simpa only [f,zero_add,(L k).property.2,mul_one] using (c.silent_at L a k 1).symm
  refine Prod.ext (Prod.ext (Subtype.ext (funext f)) ?_) (funext u)
  apply Subtype.ext
  funext s
  change a.val.1.2.val s = a.val.1.2.val 1 * (L 1).val s
  simpa only [f,zero_add,u,one_mul] using c.silent_at L a 1 s

theorem nonzero_extra (c : Spin) (L : Labels) (a : c.Null L)
    (h : a.val.1.2.val 1 ≠ 0) : c.Extra L := by
  let b := a.val.1.2.val 1
  have z := c.silent_factor L a
  change a.val = lineData L b at z
  constructor
  · intro k hk
    apply Subtype.ext
    apply Equiv.ext
    intro s
    have he := c.silent_at L a k s
    rw [z] at he
    change (0 : F) + k*(b*(L 1).val s) = k*b*(L k).val s at he
    rw [zero_add,← mul_assoc] at he
    exact mul_left_cancel₀ (mul_ne_zero hk h) he.symm
  · have he := congrArg (fun x : Data => x.1.2.val 1) a.property.1
    rw [z] at he
    change c.q.val * (b * (L 1).val (c.r 1)) = b * (L 1).val 1 at he
    rw [(L 1).property.2,mul_one] at he
    apply mul_right_cancel₀ (show b ≠ 0 from h)
    calc
      c.q.val * (L 1).val (c.r 1) * b = c.q.val * (b * (L 1).val (c.r 1)) := by ring
      _ = _ := he.trans (one_mul _).symm

end Spin

end LegendrePairs.Order25.Lines.Orbit.Tame
