module

public import ConductorDescent.Statements.ResidueWords
import ConductorDescent.Statements.Cycles
import ConductorDescent.Applications.AtTwentyFour
import ConductorDescent.Applications.DigitCounts
import ConductorDescent.Applications.PentagonLists
import ConductorDescent.Applications.PowerStability
import ConductorDescent.Applications.RatioOrder
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Examples over the fifth roots

The two tables give ordered normalized pairs at lengths 24 and 29. The tests
count every digit in the two rows and every product at every nonzero lag.
-/

public section

namespace ConductorDescent

/-- Seven meets the arithmetic conditions in the length-nineteen reduction
without already having five as a divisor. -/
theorem example_odd_alphabet : ∃ k : ℕ, 0 < k ∧ Odd k ∧ ¬ (3 ∣ k) ∧ ¬ (5 ∣ k) :=
  ⟨7, by decide, ⟨3, rfl⟩, by decide, by decide⟩

/-- The hypotheses include orders with both five and seven as factors. -/
theorem example_at_nineteen : ∃ k : ℕ, 0 < k ∧ Odd k ∧ ¬ (3 ∣ k) ∧ 35 ∣ k :=
  ⟨35, by decide, ⟨17, rfl⟩, by decide, by decide⟩

private def digits24 (x : CyclicTime 24) : Fin 5 :=
  #[0, 1, 1, 4, 2, 4, 0, 2, 2, 3, 4, 3,
    0, 4, 4, 1, 3, 1, 0, 3, 3, 2, 1, 2][x.toAdd.val]'x.toAdd.isLt

private def translated24 (x : CyclicTime 24) : Fin 5 :=
  digits24 (x * Multiplicative.ofAdd 7)

private theorem pair24 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    (powerRow ζ digits24, powerRow ζ translated24) ∈ normalizedPairs 5 (CyclicTime 24) :=
  pair_of_digit_counts hζ (by decide) digits24 translated24 5 (by decide) (by decide) (by decide)

/-- Two distinct rows give a normalized pair over a strictly enlarged alphabet. -/
theorem example_at_twenty_four :
    ∃ a : ℕ, 1 ≤ a ∧ 2 ≤ a ∧ ∃ (A B : CyclicTime 24 → ℂ),
      (A, B) ∈ normalizedPairs (5 ^ a) (CyclicTime 24) ∧ A ≠ B := by
  have hζ := Complex.isPrimitiveRoot_exp 5 (by decide)
  refine ⟨2, by decide, by decide, _, _,
    normalized_subset_of_dvd (by decide : 5 ∣ 5 ^ 2) (pair24 hζ), ?_⟩
  intro he
  have he' := hζ.pow_inj (digits24 1).isLt (translated24 1).isLt (congrFun he 1)
  exact (by decide : (digits24 1).val ≠ (translated24 1).val) he'

/-- Apply the pentagon criterion to two different rows over an enlarged alphabet. -/
theorem example_pentagons :
    ∃ (A B : CyclicTime 24 → ℂ), A ≠ B ∧ IsRow 5 A ∧ IsRow 5 B := by
  obtain ⟨_, ha, _, A, B, h, hne⟩ := example_at_twenty_four
  have p := pentagons_of_pair ha h
  exact ⟨A, B, hne, pentagon_descent A B p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2⟩

private def digits29 (x : CyclicTime 29) : Fin 5 :=
  #[0, 0, 1, 2, 2, 3, 2, 4, 1, 3, 4, 3, 0, 1, 4,
    4, 1, 0, 3, 4, 3, 1, 4, 2, 3, 2, 2, 1, 0][x.toAdd.val]'x.toAdd.isLt

private def doubled29 (x : CyclicTime 29) : Fin 5 := 2 * digits29 x

private theorem pair29 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    (powerRow ζ digits29, powerRow ζ doubled29) ∈ normalizedPairs 5 (CyclicTime 29) :=
  pair_of_digit_counts hζ (by decide) digits29 doubled29 6 (by decide) (by decide) (by decide)

/-- A normalized pair at length 29 with both ratio groups of order five.
The proof uses an alphabet of order 125. -/
theorem example_at_twenty_nine :
    ∃ a : ℕ, 1 ≤ a ∧ 2 ≤ a ∧ ∃ (A B : CyclicTime 29 → ℂ),
      (A, B) ∈ normalizedPairs (5 ^ a) (CyclicTime 29) ∧
      rowConductor A = 5 ∧ rowConductor B = 5 := by
  have hζ := Complex.isPrimitiveRoot_exp 5 (by decide)
  refine ⟨3, by decide, by decide, _, _,
    normalized_subset_of_dvd (by decide : 5 ∣ 5 ^ 3) (pair29 hζ), ?_, ?_⟩
  · exact conductor_of_distinct_digits (n := 0) hζ digits29 (fun _ => rfl)
      (x := 1) (y := Multiplicative.ofAdd 2) (by decide)
  · exact conductor_of_distinct_digits (n := 0) hζ doubled29 (fun _ => rfl)
      (x := 1) (y := Multiplicative.ofAdd 2) (by decide)

end ConductorDescent
