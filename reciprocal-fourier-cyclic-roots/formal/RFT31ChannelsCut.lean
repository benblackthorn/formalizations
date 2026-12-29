module

public import RFT31ChannelsParity
public import RFT31ChannelsAnchor

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit

variable {ω u : ℂ} {w P : Time → ℂ} {T : Finset Time} {n : ℕ}
  {z i : R} {d b c : Bool}

/-- Membership bit of the odd slot over the selected residue. -/
abbrev chosenBit (T : Finset Time) (z : R) : Bool := decide (slot true z ∈ T)

theorem chosen (hm : mass T z = 1) (b : Bool) :
    slot b z ∈ T ↔ b = chosenBit T z := by
  by_cases he : slot false z ∈ T <;> by_cases hu : slot true z ∈ T <;> cases b <;>
    simp [mass,bit,chosenBit,he,hu] at hm ⊢

theorem choiceEq (hm : mass T z = 1) : chosenBit T z = decide (diff T z = -1) := by
  by_cases he : slot false z ∈ T <;> by_cases hu : slot true z ∈ T <;>
    simp [mass,diff,bit,chosenBit,he,hu] at hm ⊢

theorem maskCut (hf : flat d T n) (hc : T.card = 13) :
    T = cut (chosenBit T 1) (chosenBit T 0) := by
  apply Finset.ext
  intro k
  rw [cutMem]
  by_cases hz : res k = 0
  · rw [ite_eq_left hz]
    have h := chosen (singleAnchor hf hc) (parity k)
    have hp : slot (parity k) 0 = k := by rw [← hz,pack]
    rw [hp] at h
    exact h
  · have hm := (oneBit hf hc hz).1
    have he := chosen hm (parity k)
    rw [pack,choiceEq hm,uniform hf hc hz,
      ← choiceEq (oneBit hf hc (by decide : (1 : R) ≠ 0)).1] at he
    rw [ite_eq_right hz]
    exact he

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels
