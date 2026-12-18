module

public import ConductorDescent.Applications.TripleRecord

/-!
# Every minimizer has the proposed sign
-/

public section

namespace ConductorDescent.Triples

private theorem lower : violations 0 = 0 := by decide +kernel

private theorem upper : violations 14 = 0 := by decide +kernel

private theorem safe {a i j : ℕ} (h : violations a = 0) (hi : i < rows) (hj : j < 14) :
    (violation (a + j)).testBit i = false := by
  have ht := congrArg (fun m : ℕ => m.testBit i) h
  simp only [violations, Nat.testBit_and, DigitCheck.mask_bit hi, Bool.true_and,
    Nat.zero_testBit] at ht
  rw [Bool.eq_false_iff, ne_eq, Plane.anyBit_iff, not_exists] at ht
  exact Bool.eq_false_iff.mpr (not_and.mp (ht j) hj)

theorem minimum_check {i j : ℕ} (hi : i < rows) (hj : j < 28) :
    (violation j).testBit i = false := by
  by_cases h : j < 14
  · simpa only [zero_add] using safe lower hi h
  have he := safe upper hi (by omega : j - 14 < 14)
  rwa [Nat.add_sub_cancel' (by omega)] at he

end ConductorDescent.Triples
