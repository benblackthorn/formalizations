module

public import Order25ProfilePhaseQuotient
public import Order25PrintedProfileCoverage
import Order25RowSecant
import Order25RowSupport
import Mathlib.Algebra.Field.ZMod

/-! Identify the dimensions of the ten phase spaces with the values in the table. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open _root_.Order25.RowIncidence (Common)
open _root_.Order25.RowIncidence.Geometry (ray Single constant_iff Q dimensions)
open ProfileData (Directions)

theorem ray_symbol (π : Directions) (k : F) :
    ray π k = lexPerm (symbol (π k)) := by
  apply Equiv.ext
  intro s
  rw [symbol_at]
  change (π k 1 - π k 0)⁻¹ * (π k s - π k 0) = (π k s - π k 0) / (π k 1 - π k 0)
  rw [div_eq_mul_inv, mul_comm]

private theorem lex_eq {i j : Fin 6} : lexPerm i = lexPerm j ↔ i = j := by
  constructor
  · intro h
    simpa only [symbol_lex] using congrArg symbol h
  · exact congrArg lexPerm

theorem ray_printed (i : Fin 10) (k : F) :
    ray (printedProfile i) k = lexPerm (printedInput i k) := by
  rw [ray_symbol]
  exact congrArg lexPerm (symbol_lex _)

theorem printed_common_iff (i : Fin 10) :
    Common (printedProfile i) ↔ ∀ k, printedInput i k = printedInput i 0 := by
  rw [← constant_iff]
  simp only [ray_printed, lex_eq]

theorem printed_single_iff (i : Fin 10) :
    Single (printedProfile i) ↔ ∃ o j : F, printedInput i o ≠ printedInput i j ∧
      ∀ k : F, k ≠ o → printedInput i k = printedInput i j := by
  unfold Single
  simp only [ray_printed, ne_eq, lex_eq]

private theorem common_zero : Common (printedProfile 0) :=
  (printed_common_iff _).mpr (by decide)

private theorem no_common (i : Fin 10) (hi : i ≠ 0) : ¬ Common (printedProfile i) :=
  fun h => (show ∀ n : Fin 10, n ≠ 0 → ¬ (∀ k : F,
      printedInput n k = printedInput n 0) by decide) i hi ((printed_common_iff i).mp h)

private theorem single_one : Single (printedProfile 1) :=
  (printed_single_iff _).mpr ⟨4,0,(by decide),by decide⟩

private theorem no_single (i : Fin 10) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    ¬ Single (printedProfile i) := fun h =>
  (show ∀ n : Fin 10, n ≠ 0 → n ≠ 1 → ¬ (∃ o j : F, printedInput n o ≠ printedInput n j ∧
      ∀ k : F, k ≠ o → printedInput n k = printedInput n j) by decide)
    i hi0 hi1 ((printed_single_iff i).mp h)

/-- The phase quotient has dimension nine for 00000, eight for 00001 and seven otherwise. -/
@[expose] def expectedPhaseDim (i : Fin 10) : ℕ :=
  if i = 0 then 9 else if i = 1 then 8 else 7

/-- Literal manuscript phase dimension column, with the physical-page identification
given separately by ProfileData.pageLinearSpace. -/
theorem printed_phase_dimension (i : Fin 10) :
    Module.finrank F (Q (printedProfile i)) = expectedPhaseDim i := by
  by_cases h0 : i = 0
  · subst i
    simpa [expectedPhaseDim] using ((dimensions _).1 common_zero).2
  · by_cases h1 : i = 1
    · subst i
      simpa [expectedPhaseDim, h0] using ((dimensions _).2.1 single_one).2
    · simpa only [expectedPhaseDim, ite_eq_right h0, ite_eq_right h1] using
        ((dimensions _).2.2 (no_common i h0) (no_single i h0 h1)).2

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
