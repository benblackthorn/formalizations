module

public import Cyc22SquareMirror
public import Cyc22SquareTargets
import Mathlib.Data.Nat.Choose.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

private theorem far_test {m n : ℕ} (h : m < 9 ∨ 13 < n)
    (t : ℕ × ℕ) (hx : t.1 ≤ 2) (hy : t.2 ≤ 2) :
    lineTest (11-m) (n-11) t = 0 := by
  rcases h with hm|hn
  · rw [lineTest, Nat.choose_eq_zero_of_lt (show t.1 < 11-m by omega),
      Nat.zero_mul, Nat.cast_zero]
  · rw [lineTest, Nat.choose_eq_zero_of_lt (show t.2 < n-11 by omega),
      Nat.mul_zero, Nat.cast_zero]

/-- The 144 central entries need just nine direct comparisons.
All farther terms vanish before evaluating any large multiplier. -/
theorem central_table {m n : ℕ} (hm : m ≤ 11) (hn : 11 ≤ n) :
    mirrorBase (lineTest (11-m) (n-11)) + 96800 * lineTest (11-m) (n-11) (0,0) =
      (multiplicity m n 11 : ℤ) * expectedRaw m n := by
  by_cases h : m < 9 ∨ 13 < n
  · have hz : expectedRaw m n = 0 := by
      unfold expectedRaw
      split <;> omega
    rw [mirrorBase,hz]
    rw [far_test h (0,0) (by decide) (by decide), far_test h (1,0) (by decide) (by decide),
      far_test h (0,1) (by decide) (by decide), far_test h (2,1) (by decide) (by decide),
      far_test h (1,2) (by decide) (by decide)]
    simp only [add_zero, mul_zero]
  · have h₁ : m=9 ∨ m=10 ∨ m=11 := by omega
    have h₂ : n=11 ∨ n=12 ∨ n=13 := by omega
    rcases h₁ with rfl|rfl|rfl <;> rcases h₂ with rfl|rfl|rfl <;> decide

theorem central_moments {q : C22ProjectiveRoot} (h : CentralMirror q)
    {m n : ℕ} (hm : m ≤ 11) (hn : 11 ≤ n) :
    (∑ T ∈ squareMasks 11, localMoment q m n 11 T) =
      (multiplicity m n 11 : ℤ) * expectedRaw m n := by
  rw [central_sum h.cap hm hn, mirror_exact h]
  exact central_table hm hn

theorem central_slice {q : C22ProjectiveRoot} (h : CentralMirror q)
    {m n : ℕ} (hm : m ≤ 11) (hn : 11 ≤ n) :
    signedSlice q m n = expectedSmall m n := by
  rw [slice_ordered q (hm.trans hn)]
  exact directed_shape hm hn (by decide) (.inr rfl)
    (fun T hT _ => caps_of_one _ (h.cap T hT)) (central_moments h hm hn)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
