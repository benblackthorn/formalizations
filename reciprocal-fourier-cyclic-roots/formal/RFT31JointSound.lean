module

public import RFT31JointHistogram
public import RFT31JointNoCarry
public import RFT31TriPower
public import RFT31NinthStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine

open RigidTrace NinthFibre

variable {ξ ω : ℂ} {x : Pair} {h : Time}

theorem from_residue (hc : zeroResidue x h) (hξ : IsPrimitiveRoot ξ 9) :
    autocorrelation (x false) ξ h + autocorrelation (x true) ξ h = -2 := by
  unfold zeroResidue at hc
  rw [encoded, expand] at hc
  obtain ⟨hf, h3, h6⟩ := no_carry (cells x h) (bounded x h) hc
  apply eq_neg_of_add_eq_zero_left
  rw [cell_eval, TripleTrace.flat_eval _ hf hξ, h3, h6]
  calc
    _ = (cells x h 0 : ℂ) * (1 + ξ ^ 3 + ξ ^ 6) := by ring
    _ = 0 := by rw [third hξ, mul_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine
