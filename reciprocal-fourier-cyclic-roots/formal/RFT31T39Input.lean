module

public import RFT31NineReaderDefinitions
public import RFT31T39Statement
public import RFT31TernScreen
public import RFT31JointReflect

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.T39Graph

open CyclicFibre NinthFibre RigidTrace
open CongruenceTorus (profile connected torsion)
open CongruenceTorus.Indexed (mateFibre fixedOrder controlled opposite)

variable {ξ ω : ℂ} {x y : Pair}

open TripleTrace Ternary26

/-- K9, the exceptional ternary input T39. Only the two anchor tests;
the half-lag requirement used for the full-fibre screen is absent. -/
theorem literal (b : Bool) :
    centered (dcBin (key 9 b)) ∧ signedTest (key 9 b) := by
  cases b
  · exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
      ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inr rfl⟩⟩
  · exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
      ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩⟩

theorem anchors_key : twoValues (key 9) := by
  intro b ξ ω hξ hω
  obtain ⟨hd, hy⟩ := literal b
  constructor
  · have hc : amplitude (key 9 b) ξ ω 0 = -1 := by
      simp only [amplitude, ZMod.val_zero, pow_zero, one_pow, mul_one]
      rw [plain]
      exact center_eval _ hd hξ
    rw [energy, hc]
    simp
  · rw [energy]
    rcases ny_value hy hξ hω with h | h
    · rw [h, jump_energy hξ]
    · rw [h, map_neg, neg_mul_neg, jump_energy hξ]

theorem paired_key : validAtRoots (key 9) := by
  apply JointNine.sound
  intro j
  fin_cases j <;> rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.T39Graph
