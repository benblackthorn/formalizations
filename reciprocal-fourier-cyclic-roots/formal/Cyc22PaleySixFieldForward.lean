module

public import Cyc22PaleySixFieldEcho
public import Cyc22PaleySixFieldDifference

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Same input M, same minority w, same output centre and step.
The earlier five-site reduction allows any position of w relative to M. -/
theorem no_outer {q : C22ProjectiveRoot} {M : Keys} {w h d : F} {A B : Signal}
    (g : ChannelsAt q M {w} (outer h d) (inner h d) A B)
    (hm : M.card = 5) (hd : d ≠ 0) : False := by
  obtain ⟨a,b,hs,he⟩ := line_shape g hm hd
  have hn : fiveAmp q B h w ≠ 0 := by
    apply g.five_spike
    rw [hm,arc_total h hd]
    decide
  have h₀ := echo_inner g 0 (by decide) (by decide)
  have h₁ := echo_inner g 1 (by decide) (by decide)
  have h₃ := echo_outer g 3 (by decide) (by decide)
  have h₅ := echo_outer g 5 (by decide) (by decide)
  rw [echo_read g.left hs he,zero_mul,zero_mul,j_zero] at h₀
  rw [echo_read g.left hs he,one_mul,one_mul] at h₁
  rw [echo_read g.left hs he] at h₃ h₅
  exact incompatible q (scale_separate hd hs) _ _ _ _ hn h₀ h₁ h₃ h₅

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
