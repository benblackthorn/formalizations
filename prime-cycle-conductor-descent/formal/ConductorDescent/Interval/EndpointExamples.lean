module

public import ConductorDescent.Interval.EndpointFamilies
public import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.NormNum.Prime

/-!
# The endpoint identity at order forty-three

Here 143 − 11 is the coefficient of the circle count. The identity
also applies when the set of circles is empty.
-/

public section

namespace ConductorDescent.Examples

/-- The ambient hypotheses for the two-level criterion hold at 43 sites.
This does not assert the existence of a normalized pair or a rephasing. -/
theorem arithmetic_at_forty_three :
    let G := Multiplicative (ZMod 43)
    Nat.Prime 11 ∧ 11 ≤ (11 : ℕ) ∧ Fintype.card G = 4 * 11 - 1 ∧
      FeitThompson G ∧ 11 = Nat.minFac 121 ∧ 11 = Nat.minFac 143 := by
  intro G
  exact ⟨by norm_num, le_rfl, by rw [Fintype.card_multiplicative, ZMod.card],
    fun _ => inferInstance, by norm_num, by norm_num⟩

/-- The smallest prime in the endpoint theorem, on an abelian time group. -/
theorem extra_pairs_at_forty_three :
    let G := Multiplicative (ZMod 43)
    (normalizedPairs 143 G).encard =
      (normalizedPairs 11 G).encard + 132 * (circles 11 G).encard := by
  intro G
  obtain ⟨_, lo, size, ft, _, least⟩ := arithmetic_at_forty_three
  have counts := (endpoint_families 143 11 G (by decide) least lo size ft).2.2
  rw [show 143 - 11 = 132 by decide, Nat.cast_ofNat] at counts
  exact counts

end ConductorDescent.Examples
