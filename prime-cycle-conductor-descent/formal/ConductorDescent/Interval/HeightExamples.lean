module

public import ConductorDescent.Interval.BinaryBalance
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.Coefficients
import ConductorDescent.Interval.Signs

/-!
# Two checks of the predicate for a circle

A binary pair can meet all the conditions on the heights. Reversing just
one of the height functions fails the lag test. The example has length
seven, and does not settle existence at a prime of at least eleven.
-/

public section

namespace ConductorDescent.Interval

namespace BinaryHeights

private theorem words (b : Bool) : IsRow 2 (W b) := fun x => squares (bit b x)

private theorem total (b : Bool) : rowSum (W b) = -1 := by
  simpa using cycle_sum (by decide : 1 < 2) (cycles b) 1

theorem success : (P, U) ∈ successfulAssignments 2 Time := by
  have pattern : HeightPattern triple triple := by
    have perm : MatchesTriple triple triple := ⟨Equiv.refl _, .inl rfl⟩
    exact ⟨perm, perm⟩
  refine ⟨⟨⟨words false, words true, ?_⟩, total false, total true⟩,
    ⟨triple, triple, cycles false, cycles true, pattern⟩, balance⟩
  intro t ht
  have row := corrected_row (P := P) (words false) (words true) t
  have e := weighted_sum (by decide : 1 < 2) row (heightDifference U t) (balance t ht) 1
  simp only [one_zpow, mul_one, corrected_sum] at e
  exact eq_neg_of_add_eq_zero_right e

end BinaryHeights

end ConductorDescent.Interval

namespace ConductorDescent.Examples

open ConductorDescent.Interval.BinaryHeights

/-- The binary example tests the hypotheses on the cycles and the heights.
Reversing the second triple keeps those properties but changes a pooled lag.
The prime 2 lies outside the range of the two-level criterion. -/
theorem assignment_at_seven :
    let V := (U.1, -U.2)
    Fintype.card Time = 7 ∧ P ∈ normalizedPairs 2 Time ∧
    CycleHeights 2 P.1 U.1 triple ∧ CycleHeights 2 P.2 U.2 triple ∧
    (∀ d : ℕ, (∀ i, (d : ℤ) ∣ triple i) → (∀ i, (d : ℤ) ∣ triple i) → d = 1) ∧
    PreservesPooledLags P U ∧ CycleHeights 2 P.2 V.2 (-triple) ∧
      ¬ PreservesPooledLags P V := by
  intro V
  have pair := success.1
  have test (H : SiteHeights Time) :=
    Interval.preserves_iff (U := H) Nat.prime_two pair
  have size : Fintype.card Time = 7 := ZMod.card 7
  refine ⟨size, pair, cycles false, cycles true, ?_, (test U).mpr balance,
    Interval.negative_row (cycles true), ?_⟩
  · intro d dvd _
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (dvd 0))
  · intro pres
    let t : Time := Multiplicative.ofAdd 1
    have same := (test V).mp pres t (by decide) (-1) _ (squares true) _ (squares false)
    exact (by decide : (4 : ℕ) ≠ 0) (reversed.2.symm.trans (same.trans reversed.1))

end ConductorDescent.Examples
