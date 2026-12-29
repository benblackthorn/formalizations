module

public import RFT31ChannelsHalves

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit

variable {ω u : ℂ} {w P : Time → ℂ} {T : Finset Time} {n : ℕ}
  {z i : R} {d b c : Bool}

theorem recover (hω : IsPrimitiveRoot ω 26) (hs : rowSource ω P w)
    (hp : signedTable d u P) (b c : Bool) :
    (∑ k ∈ cut b c, w k) = 26 * (count d b c : ℂ) := by
  have h₁ : P (base 0) = 26 := by
    rw [hp.1,show evenLag d 0 = 26 by cases d <;> decide,Int.cast_ofNat]
  have h₂ : P (alt 0) = if d then (-4 : ℂ) else 2 := by
    rw [hp.2,show oddImag d 0 = 0 by cases d <;> decide,
      show oddReal d 0 = (if d then (-4 : ℤ) else 2) by cases d <;> decide]
    cases d <;> norm_num
  rw [switched,wholeHalf hω hs,mode,h₁,h₂]
  cases b <;> cases c <;> cases d <;>
    norm_num [anchor,count,sign,RF.T41.Fourteen.Newton.JZero.spin,hs.2.2.1,hs.2.2.2]

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels
