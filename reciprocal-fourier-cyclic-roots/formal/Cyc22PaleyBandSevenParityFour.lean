module

public import Cyc22PaleyBandSevenParityAffine
public import Cyc22PaleyBandSevenParitySecond
public import Cyc22PaleyBandSevenParityTwins

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

variable {K : Type*} [Field K] [CharP K 2]

theorem frame_survives (w : Wave K) (p : Panel) (h : p.total = 0) (t : Kind)
    (he : ∀ k, k ≠ 0 → Dead w k p t) : False := by
  have h₁ := fun k hk => eliminate w hk p h t (he k hk)
  cases t
  · exact h₁ 1 one_ne_zero
  · exact second_survives w p h₁
  · exact second_twins w p h₁
  · exact third_survives w p h₁

/-- Four by four is always detected at some nontrivial frequency.
We do not assert that a specified finite-field zero lifts to a complex
zero. All nonzero frequencies will come from the same integral relation. -/
theorem four_detects (w : Wave K) {R S : Keys} (hr : R.card = 4) (hs : S.card = 4)
    (he : ∀ l, l ≠ 0 → Failure w R S l) : False := by
  obtain ⟨t,b,a,ha,rfl⟩ := every_frame hr
  obtain ⟨p,c,hp,rfl⟩ := centered_panel hs
  apply frame_survives w p hp t
  intro k hk
  have h₁ := move_to_frame w (k/a) b a c ha t p (he _ (div_ne_zero hk ha))
  rw [div_mul_cancel₀ _ ha] at h₁
  exact h₁

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
