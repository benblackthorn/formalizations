module

public import ConductorDescent.NineMotion.Middle.Coefficients
public import ConductorDescent.NineMotion.Middle.Form
import ConductorDescent.Applications.OddInventory
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# An integer test with twenty-nine entries

The two lists specify one test, used also after every nonzero
change of time coordinate. We check the two sums and all entries
of the kernel against the coefficients used in the search.
-/

public section

namespace ConductorDescent.NineMotion.Middle

open Finset

/-- Integer coordinates along 1 in the test using a primitive sixth root. -/
@[expose] def first (j : Site) : ℤ :=
  ([4, 5, 4, 3, 1, 0, -2, -3, -4, -5, -6, -7, -7, -7, -6,
    -5, -5, -3, -2, 0, 1, 3, 4, 5, 6, 6, 7, 7, 6] : List ℤ).getD j.val 0

/-- Integer coordinates along the primitive sixth root in the directed test. -/
@[expose] def second (j : Site) : ℤ :=
  ([0, 1, 3, 4, 5, 6, 7, 7, 7, 6, 6, 5, 4, 2, 1,
    -1, -2, -4, -5, -6, -6, -7, -7, -7, -6, -5, -4, -3, -1] : List ℤ).getD j.val 0

/-- Coefficient of the directed integer test at the specified lag. -/
@[expose] def kernel (j : Site) : ℤ :=
  kernelCoefficients.getD j.val 0

/-- Sum the first n terms of an integer sequence starting at index zero. -/
@[expose] def addUp (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => addUp f n + f n

theorem addUp_sum (f : ℕ → ℤ) (n : ℕ) : addUp f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp, ih, sum_range_succ]

theorem addUp_sites (f : Weights) : addUp (fun i => f i) 29 = ∑ i, f i := by
  rw [addUp_sum, OddCatalog.sum_sites]
  simp only [ZMod.natCast_zmod_val]

private theorem sums : addUp (fun i => first i) 29 = 0 ∧ addUp (fun i => second i) 29 = 0 := by
  decide +kernel

theorem first_zero : ∑ i, first i = 0 := (addUp_sites first).symm.trans sums.1

theorem second_zero : ∑ i, second i = 0 := (addUp_sites second).symm.trans sums.2

private theorem values : ∀ d : Site,
    addUp (fun i => form (first (i+d)) (second (i+d)) (first i) (second i)) 29 = kernel d := by
  decide +kernel

theorem test_kernel : test first second = kernel := by
  ext d
  exact (addUp_sites (fun i => form (first (i+d)) (second (i+d)) (first i) (second i))).symm.trans
    (values d)

theorem kernel_zero : ∑ i, kernel i = 0 := by
  rw [← test_kernel, test_zero first_zero second_zero]

theorem at_zero : kernel 0 = 1012 := by decide

theorem bound_kernel : ∀ i, -2048 ≤ kernel i ∧ kernel i ≤ 2048 := by decide +kernel

theorem change {d : Site} (hd : d ≠ 0) (f : Weights) :
    (∑ i, f (d*i)) = ∑ i, f i := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact Equiv.sum_comp (Equiv.mulLeft₀ d hd) f

theorem change_test {d : Site} (hd : d ≠ 0) (i : Site) :
    test (fun x => first (d*x)) (fun x => second (d*x)) i = kernel (d*i) := by
  rw [← test_kernel, test, test]
  simp_rw [mul_add]
  exact change hd (fun j => form (first (j+d*i)) (second (j+d*i)) (first j) (second j))

theorem row_test {d : Site} (hd : d ≠ 0) (S T : Mask) :
    0 ≤ ∑ i, score S T i * kernel (d*i) := by
  simp_rw [← change_test hd]
  exact test_nonneg _ _ _ _

end ConductorDescent.NineMotion.Middle
