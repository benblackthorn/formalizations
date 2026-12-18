module

public import ConductorDescent.Further.Range.Residues
public import ConductorDescent.Further.Range.Final
import Mathlib.Tactic.NormNum.Prime

/-!
# Two reductions checked on the nonzero residues modulo eleven
-/

public section

namespace ConductorDescent.Examples

private theorem in_range : InPrimaryRange 11 (Fintype.card (ZMod 11)ˣ + 1) := by
  rw [ten_units]
  unfold InPrimaryRange
  decide

/-- The projection is normalized, and eleven divides the row conductor. -/
theorem projection_at_ten :
    let W := residues 11
    let π := primaryProjection 143 11
    11 ∣ rowConductor W ∧
      (π ∘ W, π ∘ W) ∈ normalizedPairs (11 ^ Nat.factorization 143 11) (ZMod 11)ˣ := by
  intro W π
  obtain ⟨r, _, _, _, only, each, project, _⟩ := primary_range_descent 143 11 (ZMod 11)ˣ
    (by decide) (by norm_num) (by decide) (by have := ten_units; omega) in_range
      ⟨_, residues_at_ten.1⟩
  have eq := only 11 (by norm_num) (by rw [ten_units]) (by decide)
  subst r
  exact ⟨(each W W residues_at_ten.1).1, project _ residues_at_ten⟩

/-- A single slot meets the strict bound on the comparison exponent. -/
theorem one_slot_at_ten : (legendrePairs 11 (ZMod 11)ˣ).Nonempty :=
  (fixed_cycle_existence 143 11 11 1 (ZMod 11)ˣ (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide)
    (by have := ten_units; omega) (by rw [ten_units]) in_range).mp
      ⟨_, residues_at_ten.1⟩

end ConductorDescent.Examples
