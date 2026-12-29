module

public import RFT31MinorFinite

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {ω : ℂ} {x v : ZMod n → ℂ} {d C : ℕ}

/-- Same individual profile, or mate of a fixed row with the opposite graph.
The choice of a minor occurs inside each solution's certificate. -/
theorem bound : effective := by
  intro n inst ω K v C hω hk hv hw
  constructor
  · intro hc
    apply controls hv.1
    intro x hx
    obtain ⟨h0, ht, he⟩ := hx
    obtain ⟨hr, hs⟩ := fixed_binding hω hk hw hc ht he
    exact actual_certificate hv ht h0 hr hs
  · intro hc
    apply controls hv.1
    intro x hx
    obtain ⟨h0, ht, hm⟩ := hx
    obtain ⟨hr, hs⟩ := mate_binding hω hk hv hw hc ht hm
    exact actual_certificate hv ht h0 hr hs

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
