module

public import ConductorDescent.Applications.BinaryOverlap
import ConductorDescent.Applications.OppositePairs
import ConductorDescent.Applications.OverlapLower

/-!
# A nonsquare slope with a nondivisible intersection

The five possible subset sizes require five comparisons. The
multiples used in the lower bound are 0, 0, 5, 10 and 20.
-/

public section

namespace ConductorDescent.BinaryOverlap

theorem nondivisible_line {S : Finset (ZMod 29)} (hm : 5 ∣ S.card)
    (hp : 0 < S.card) (hl : S.card < 29) :
    ∃ q ∈ parameters, ¬ 5 ∣ (line S q).card := by
  by_contra! h
  have hu := overlap_upper S
  have h₀ := overlap_lower S h (by decide : 5 ∣ 0)
  have h₅ := overlap_lower S h (by decide : 5 ∣ 5)
  have h₁₀ := overlap_lower S h (by decide : 5 ∣ 10)
  have h₂₀ := overlap_lower S h (by decide : 5 ∣ 20)
  have hc : S.card = 5 ∨ S.card = 10 ∨ S.card = 15 ∨ S.card = 20 ∨ S.card = 25 := by omega
  rcases hc with hc | hc | hc | hc | hc <;> rw [hc] at hu h₀ h₅ h₁₀ h₂₀ <;> omega

end ConductorDescent.BinaryOverlap
