module

public import RFT31RatioSubtract
public import RFT31SixSiteResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin T39Parity

variable {A B : Time → Time → ℂ} {x y : Time → ℂ} {w : Time → ℂ}
  {ω u : ℂ} {s : Bool → ℂ}

theorem periodRead (hω : IsPrimitiveRoot ω 26) (ha : calibrated u ω w)
    (hx : x ∈ actual ω w) (i : R) :
    period x (base i) - period x (alt i) = T39Six.oddTarget u i := by
  obtain ⟨P,hP,hq⟩ := ha
  have he : period x = P := by
    apply forward_injective hω
    funext k
    rw [hP,← profile_transform hω]
    exact hx.2.2 k
  rw [he,hq]

theorem sixOccupied (hω : IsPrimitiveRoot ω 26) (ha : calibrated u ω w)
    (hx : x ∈ actual ω w) (hs : splitRow x) : (occupied x).card = 6 := by
  have he : ((occupied x).card : ℂ) * 4 = 24 := by
    rw [← zeroGap (occupied x) (entries x) (fun i _ => hx.2.1 (base i)),lagRead hs,
      periodRead hω ha hx,show T39Six.oddTarget u 0 = 24 by rfl]
  have hc : (occupied x).card * 4 = 24 := by exact_mod_cast he
  omega

theorem noSplit (hω : IsPrimitiveRoot ω 26) (hu : u^3 = 1) (ha : calibrated u ω w) :
    obstruction ω w := by
  intro x hx hs
  exact T39Six.sixSites u hu (occupied x) (entries x)
    (sixOccupied hω ha hx hs) (fun i _ => hx.2.1 (base i))
    (fun h => (lagRead hs h).trans (periodRead hω ha hx h))

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio
