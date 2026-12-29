module

public import RFT31T39WordTables
public import RFT31ChannelsHalves

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

variable {ω u ξ : ℂ} {d : Bool} {w P : Time → ℂ}

theorem sums : ∀ d : Bool,
    (∑ i, evenLag d i) = 14 ∧ (∑ i, oddReal d i) = -13 ∧ (∑ i, oddImag d i) = 0 := by
  decide

theorem atAnchor (hω : IsPrimitiveRoot ω 26) (hp : signedTable d u P) (b : Bool) :
    read (forward ω) P (slot b 0) = 14 + sign b * (-13) := by
  rw [labelExpansion hω]
  simp only [ch,CongruenceTorus.character,ZMod.val_zero,pow_zero,one_pow,one_mul,mode,
    hp.1,hp.2]
  obtain ⟨he,hr,hi⟩ := sums d
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Int.cast_sum,← Int.cast_sum,← Int.cast_sum,he,hr,hi]
  simp

theorem authentic (hω : IsPrimitiveRoot ω 26) (hu : IsPrimitiveRoot u 3) (d : Bool) :
    rowSource ω (period (source d u)) (read (forward ω) (period (source d u))) := by
  refine ⟨⟨source d u,?_,rfl⟩,rfl,?_,?_⟩
  · intro j
    rw [source,CongruenceTorus.pow_flip,hu.pow_eq_one,one_pow]
  · have h := atAnchor hω (measured hu d) false
    rw [slotZero] at h
    norm_num [anchor,sign,RF.T41.Fourteen.Newton.JZero.spin] at h
    exact h
  · have h := atAnchor hω (measured hu d) true
    rw [slotZero] at h
    norm_num [anchor,sign,RF.T41.Fourteen.Newton.JZero.spin] at h
    exact h

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word
