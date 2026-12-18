module

public import ConductorDescent.Interval.HeightExamples
import ConductorDescent.Interval.Conductors
public import ConductorDescent.Statements.SmallPrimes
import ConductorDescent.Interval.Circles

/-!
# A nonbinary point on the seven-site circle

At the parameter i the order modulo the starting alphabet is two.
Both rows have conductor four.
-/

public section

namespace ConductorDescent.Examples

open ConductorDescent.Interval.BinaryHeights

/-- On the seven-site pair the two rows use the same triple.
The classification puts that triple in one of the three moving shapes. -/
theorem shape_at_seven :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ MatchesTriple triple (movingHeights k) := by
  obtain ⟨size, pair, left, right, prim, pres, _, _⟩ := assignment_at_seven
  obtain ⟨k, lo, hi, shape, _⟩ :=
    binary_shapes Time size P pair U triple triple left right prim pres
  exact ⟨k, lo, hi, shape⟩

/-- A joint input for the test, the parameter criterion and the ratio groups. -/
theorem phase_at_seven :
    let Q := rephase P U Complex.I
    (P, U) ∈ successfulAssignments 2 Time ∧
      PreservesPooledLags P U ∧ ¬ PreservesPooledLags P (U.1, -U.2) ∧
      Set.InjOn (rephase P U) {z : ℂ | ‖z‖ = 1} ∧
      Q ∈ normalizedPairs 4 Time ∧ Q ∉ normalizedPairs 2 Time ∧
      ratioGroup Q.1 = ratioGroup Q.2 ∧
      rowConductor Q.1 = 4 ∧ rowConductor Q.2 = 4 := by
  intro Q
  have len : Fintype.card Time = 4 * 2 - 1 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have h := Interval.consecutive success
  have test := circle_test 2 Time (by decide) len P U (Interval.forget_rule h)
  obtain ⟨_, _, _, _, _, _, _, bad⟩ := assignment_at_seven
  have large := circle_parameters 4 2 Time (by decide) (by decide) (by decide) len P U h
  have small := circle_parameters 2 2 Time (by decide) (by decide) (by decide) len P U h
  have ratios := circle_conductors 2 Time (by decide) len P U h Complex.I Complex.norm_I
  have four : Complex.I ∈ roots 4 := by
    change Complex.I ^ 4 = 1
    rw [show 4 = 2 * 2 by rfl, pow_mul, Complex.I_sq]
    norm_num
  have two : Complex.I ∉ roots 2 := by
    change ¬Complex.I ^ 2 = 1
    rw [Complex.I_sq]
    norm_num
  have least : IsLeast {j : ℕ | 0 < j ∧ Complex.I ^ j ∈ roots 2} 2 := by
    refine ⟨⟨by decide, ?_⟩, ?_⟩
    · change (Complex.I ^ 2) ^ 2 = 1
      rw [Complex.I_sq]
      norm_num
    rintro j ⟨pos, mem⟩
    by_contra! h
    have : j = 1 := by omega
    exact two (by simpa [this] using mem)
  exact ⟨success, test.1, bad, large.1, (large.2 _ Complex.norm_I).mpr four,
    fun h => two ((small.2 _ Complex.norm_I).mp h), ratios.1, (ratios.2.1 2 least).2⟩

end ConductorDescent.Examples
