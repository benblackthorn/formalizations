module

public import Cyc22LiveMove

public section

/- A bijection on ordered pairs. There is no division by a stabilizer. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary

/-- Pair of finite cyclic site sets for the boundary test. -/
abbrev Pair := RF.CyclicRootRoles.At22.Mask
/-- Permutation of mask pairs by reflected frequency complement and row complement. -/
@[expose] def turn : Pair ≃ Pair where
  toFun p := (freqZeros p.2, p.1ᶜ)
  invFun p := (p.2ᶜ, freqZeros p.1)
  left_inv p := by simp [frequency_reverse]
  right_inv p := by simp [frequency_reverse]

theorem four_turns (p : Pair) : turn (turn (turn (turn p))) = p := by
  apply Prod.ext <;> apply Finset.ext <;> intro i <;> simp [turn, freqZeros]

theorem turn_iff {q : ℂ} (hq : IsPrimitiveRoot q 22) (p : Pair) :
    Live q p.1 p.2 ↔ Live q (turn p).1 (turn p).2 := by
  constructor
  · exact moving hq
  · intro h
    have h4 : Live q (turn (turn (turn (turn p)))).1
        (turn (turn (turn (turn p)))).2 := moving hq (moving hq (moving hq h))
    rw [four_turns] at h4
    exact h4

end Cyc22.LengthInterface.Boundary
end
