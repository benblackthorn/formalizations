module

public import Cyc22SquareFullCounts
public import Cyc22SquareEuler
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Combined central symmetry, simple count, tie and band requirements. -/
structure LabelledChecks (q : C22ProjectiveRoot) : Prop where
  central : CentralMirror q
  elementary : SimpleCounts q
  ties : BandTieFull q
  bands : FiveBands

theorem labelled_small {q : C22ProjectiveRoot} (h : LabelledChecks q)
    {m n : ℕ} (hm : m ≤ 11) (hmn : m ≤ n) :
    signedSlice q m n = expectedSmall m n := by
  by_cases h₁ : 11 ≤ n
  · exact central_slice h.central hm h₁
  have hn : n < 11 := by omega
  rw [slice_ordered q hmn]
  unfold restrictedScore
  rw [native_sign hmn,expectedSmall]
  by_cases h₂ : m < n ∨ m < 6
  · rw [simple_total h.elementary ⟨hmn,hn,h₂⟩]
  have he : m = n := by omega
  subst n
  have hl : 6 ≤ m := by omega
  have hu : m ≤ 10 := by omega
  rw [diagonal_total h.ties hl hu,five_expected h.bands hl hu]

theorem labelled_sorted {q : C22ProjectiveRoot} (h : LabelledChecks q)
    {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ 22) : signedSlice q m n = expectedSorted m n := by
  by_cases hm : m ≤ 11
  · rw [expectedSorted,ite_eq_left hm]
    exact labelled_small h hm hmn
  · rw [expectedSorted,ite_eq_right hm,slice_cross q hmn hn]
    exact labelled_small h (by omega) (by omega)

theorem labelled_shape {q : C22ProjectiveRoot} (h : LabelledChecks q)
    {m n : ℕ} (hm : m ≤ 22) (hn : n ≤ 22) : signedSlice q m n = expected m n := by
  by_cases hmn : m ≤ n
  · rw [expected,ite_eq_left hmn]
    exact labelled_sorted h hmn hn
  · rw [expected,ite_eq_right hmn,slice_swap]
    exact labelled_sorted h (by omega) hm

/-- No LowBlocks or old numerical tables enter as proofs. The central,
strict, tie and diagonal inputs are displayed above on actual masks. -/
theorem euler_of_labelled {q : C22ProjectiveRoot} (h : LabelledChecks q) :
    -(c22PhysicalProjectiveDecone q).projectiveRankEuler = (495308262856 : ℤ) := by
  apply (negative_euler_iff_flexible q).mpr
  rw [size_partition,← target_total]
  refine Finset.sum_congr rfl fun m hm => ?_
  unfold targetRow
  refine Finset.sum_congr rfl fun n hn => ?_
  exact labelled_shape h (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hn))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
