module

public import BHP9ShortProduct
public import BHP9ScalarCheck
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Group.Action.Defs

public section

/- Two literal trace rows. The small certificate is checked on the original letter. -/
namespace BHP9.Packing.ShortTest

open Butson.SheetMeasure.Physical (Balanced)
open Butson.TensorScale.Literal.Bridge (letters)

/-- The two possible pairings of a fourth-power trace and its quadratic coefficient. -/
@[expose] def Row (c : ℤ) (s : ℂ) : Prop :=
  (c = 40512 ∧ s = 2/3) ∨ (c = 31296 ∧ s = 4/3)

theorem scalar (c : ℤ) (s : ℂ) (row : Row c s) :
    ¬ Scalar.IntegralChecks (c-30*1296) 0 3888 ∧
    (Scalar.value (c-30*1296) 0 3888 : ℂ) = (2-s^2)^2-2 := by
  unfold Row at row
  rcases row with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by decide, by norm_num [Scalar.value]⟩
  · exact ⟨by decide, by norm_num [Scalar.value]⟩

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {ζ : ℂ}

theorem packet (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12)
    (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H)
    (c : ℤ) (s h : ℂ) (row : Row c s) (hh : h^4 = 1)
    (tr : (((6 : ℂ) • letters 12 H 1)^4).trace = (c : ℂ))
    (cert : Check ((6 : ℂ) • letters 12 H 1) s h) :
    1296 * (fourth H hz ht hb false).trace = (c : ℂ) ∧
    ¬ Scalar.IntegralChecks (c-30*1296) 0 3888 ∧
    cubic (fourth H hz ht hb false) (Scalar.value (c-30*1296) 0 3888 : ℂ) := by
  obtain ⟨bad, val⟩ := scalar c s row
  rw [Fifth.ordered_fourth, val]
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul,
    show (6 : ℂ)^4 = 1296 by norm_num] at tr
  exact ⟨tr, bad, cubic_of_check (letters 12 H 1) s h hh cert⟩

end BHP9.Packing.ShortTest
