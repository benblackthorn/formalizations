module

public import RFT31ChannelsParts
public import RFT31ChannelsCut
public import RFT31ChannelsRecover

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit

variable {ω u : ℂ} {w P : Time → ℂ} {T : Finset Time} {n : ℕ}
  {z i : R} {d b c : Bool}

theorem signedMasks (hω : IsPrimitiveRoot ω 26) (hu : IsPrimitiveRoot u 3)
    (hs : rowSource ω P w) (hp : signedTable d u P) : classified d w := by
  intro T n hn hne ht
  have hf := channelFlat hω hu hs hp ht
  have he := maskCut hf (cardThirteen hf hn hne)
  refine ⟨_,_,he,?_⟩
  rw [he,recover hω hs hp] at ht
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (26 : ℂ) ≠ 0) ht).symm

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels
