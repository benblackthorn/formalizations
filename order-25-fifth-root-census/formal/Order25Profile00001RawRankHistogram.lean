module

public import Order25Profile00001AllChecked
import Mathlib.Data.Finset.Card

/-! Compute the rank histogram and the sum of 5^(25 − rank) for profile 00001. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open scoped BigOperators

/-- Rank of the 25 by 45 gauge and permutation matrix for the indexed stabilizer element. -/
@[expose] def rawRank00001 (i : Fin 16) : ℕ :=
  (rawGauge00001 (tickets00001 i)).rank

private theorem read_rank (i : Fin 16) :
    rawRank00001 i = (tickets00001 i).pivots.length :=
  (allChecked00001 i).raw_rank

/-- Number of the sixteen stabilizer elements with combined matrix rank r. -/
@[expose] def rawMultiplicity00001 (r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 16)).filter (fun i => rawRank00001 i = r)).card

/-- Exhaustive raw matrix rank histogram on the exact sixteen ticket labels.
This is not yet a statement about physical fixed fibres or Burnside classes. -/
theorem raw_rank_histogram00001 :
    (∀ i : Fin 16, rawRank00001 i = 17 ∨ rawRank00001 i = 19 ∨ rawRank00001 i = 20 ∨
      rawRank00001 i = 22 ∨ rawRank00001 i = 23) ∧
    rawMultiplicity00001 17 = 1 ∧ rawMultiplicity00001 19 = 1 ∧ rawMultiplicity00001 20 = 2 ∧
    rawMultiplicity00001 22 = 8 ∧ rawMultiplicity00001 23 = 4 := by
  simp only [rawMultiplicity00001,read_rank]; decide

/-- Exact sum of powers of the raw matrix codimensions. No physical readback is used. -/
theorem raw_codimension_power_sum00001 :
    (∑ i : Fin 16, (5:ℕ)^(25-rawRank00001 i)) = 413600 := by
  simp only [read_rank]; decide

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
