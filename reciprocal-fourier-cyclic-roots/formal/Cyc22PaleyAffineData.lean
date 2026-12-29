module

public import Cyc22PaleyTwoArgument

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Both affine coefficients come from the same physical relation
and are complex numbers. No mod-11 transport of these coefficients. -/
theorem physical_affine {q : C22ProjectiveRoot} {C D X : Keys} {h k y : F}
    {A B : Signal} (b : TwoHoles C D h k) (hx : X.card = 6)
    (v : ChannelsAt q X {y} C D A B) :
    ∃ a d : ℂ, ∀ t ∈ normalSites h k y X,
      signedWave q (normalKeys h k C) (normalKeys h k D) t = a + d * capWave q t := by
  let c := B y * capWave q (h*y)
  have hc : c ≠ 0 := mul_ne_zero (v.nine_spike b.toTwoKeys hx) (capWave_ne q _)
  refine ⟨ft q A h / c,ft q A k * capWave q (-((k-h)*y)) / c,?_⟩
  intro t ht
  obtain ⟨x,hs,rfl⟩ := normalSites_view ht
  apply affine_div hc
  rw [normalized_wave q b.distinct]
  have e := two_probe b v hs
  rw [normalized_phase q h k x y,← mul_assoc] at e
  exact e

theorem physical_completion {q : C22ProjectiveRoot} {C D X : Keys} {h k y : F}
    {A B : Signal} (b : TwoHoles C D h k) (hx : X.card = 6)
    (v : ChannelsAt q X {y} C D A B) :
    NormalCompletion (normalKeys h k C) (normalKeys h k D) 1 0 false ∨
    NormalCompletion (normalKeys h k C) (normalKeys h k D) 0 1 true := by
  obtain ⟨_,_,he⟩ := physical_affine b hx v
  exact normal_completion q (normalized_split b) (normalSites_size b.distinct y hx) he

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
