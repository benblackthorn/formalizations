module

public import ConductorDescent.Applications.DigitPlanes
import Mathlib.Algebra.Field.ZMod

/-!
# Reading the scalar operations

Each identity reduces to a truth table on at most six bits.
In particular no invariant is needed on the two spare bits of
a zero entry.
-/

public section

namespace ConductorDescent.DigitCheck

variable (x y : Lanes) (b i : ℕ)

theorem at_nonzero : x.nz.testBit i = true ↔ x.atBit i ≠ 0 := by
  rw [Lanes.atBit]
  exact (by decide : ∀ z t s, z = true ↔ value z t s ≠ 0) _ _ _

theorem at_blank : blank.atBit i = 0 := by
  simp [blank, Lanes.atBit, value]

theorem at_mark : (mark b).atBit i = if b.testBit i then 1 else 0 := by
  simp [mark, Lanes.atBit, value]

theorem at_select :
    (select b x y).atBit i = if b.testBit i then x.atBit i else y.atBit i := by
  simp only [Lanes.atBit, select, choose, ← NatOps.band, ← NatOps.bxor,
    Nat.testBit_xor, Nat.testBit_and]
  cases b.testBit i <;> simp [show ∀ x y : Bool, (y ^^ (x ^^ y)) = x from by decide]

theorem at_retain :
    (retain b x).atBit i = if b.testBit i then x.atBit i else 0 := by
  simp only [Lanes.atBit, retain, ← NatOps.band,
    Nat.testBit_and]
  cases b.testBit i <;> simp [value]

theorem at_minus : (minus x).atBit i = -x.atBit i := by
  simp only [Lanes.atBit, minus, ← NatOps.bxor,
    Nat.testBit_xor]
  exact (by decide : ∀ z t s, value z t (s ^^ z) = -value z t s) _ _ _

theorem at_reciprocal : (reciprocal x).atBit i = (x.atBit i)⁻¹ := by
  simp only [Lanes.atBit, reciprocal, ← NatOps.bxor,
    Nat.testBit_xor]
  have h : ∀ t s, value true t (s ^^ t) * value true t s = 1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  cases x.nz.testBit i
  · simp [value]
  symm
  apply inv_eq_of_mul_eq_one_left
  exact h _ _

theorem at_times : (times x y).atBit i = x.atBit i * y.atBit i := by
  simp only [Lanes.atBit, times, ← NatOps.band, ← NatOps.bxor,
    Nat.testBit_xor, Nat.testBit_and]
  exact (by decide : ∀ z t s w u r, value (z && w) (t ^^ u) (s ^^ r ^^ (t && u)) =
    value z t s * value w u r) _ _ _ _ _ _

theorem at_diff : (diff x y).atBit i = x.atBit i - y.atBit i := by
  simp only [Lanes.atBit, diff, choose, ← NatOps.band, ← NatOps.bxor,
    Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  generalize x.nz.testBit i = z
  generalize x.two.testBit i = t
  generalize x.neg.testBit i = s
  generalize y.nz.testBit i = w
  generalize y.two.testBit i = u
  generalize y.neg.testBit i = r
  decide +revert

theorem at_plus : (plus x y).atBit i = x.atBit i + y.atBit i := by
  rw [plus, at_diff, at_minus, sub_neg_eq_add]

end ConductorDescent.DigitCheck
