module

public import Cyc22PaleyDoubleFree

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits.Center
  renaming localKey → twoCoord

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Difference of a signed wave and a phase-adjusted translate. -/
@[expose] def gapWave (q : C22ProjectiveRoot) (P N : Keys) (c d t : F) : ℂ :=
  signedWave q P N t - capWave q (-(c*d)) * signedWave q P N (t+d)

/-- The wave difference is affine in the basic character on the selected set. -/
abbrev GapLine (q : C22ProjectiveRoot) (P N T : Keys) (c d : F) : Prop :=
  ∃ a b : ℂ, ∀ t ∈ T, gapWave q P N c d t = a + b * capWave q t

variable {q : C22ProjectiveRoot} {X C D : Keys} {y w r h k : F} {A B : Signal}

theorem double_scale (hk : h ≠ k) (r y w : F) :
    -(twoCoord h k r * ((w-y)*(k-h))) = (h-r)*(w-y) := by
  rw [twoCoord,mul_comm (w-y) (k-h),← mul_assoc,
    div_mul_cancel₀ _ (sub_ne_zero.mpr hk.symm)]
  ring

/-- The shared site is retained in the positive word. Its two
terms cancel at the actual root. The ordering h,k in the shift
is the same one used to scale the five missing-site arguments. -/
theorem shared_affine (hn : y ≠ w) (hx : X.card = 6) (b : TwoHoles C D h k)
    (v : ChannelsAt q X {y,w} C D A B) (hz : ft q B r = 0) :
    GapLine q (normalKeys h k C) (normalKeys h k D)
      (normalSites h k y X) (twoCoord h k r) ((w-y)*(k-h)) := by
  let a := B y * capWave q (h*y)
  have ha : a ≠ 0 := mul_ne_zero (shared_pulse_ne hn hx b.toTwoKeys v hz) (capWave_ne q _)
  refine ⟨ft q A h / a,ft q A k * capWave q (-((k-h)*y)) / a,?_⟩
  intro t ht
  obtain ⟨x,hs,rfl⟩ := normalSites_view ht
  apply affine_div ha
  rw [gapWave,show (y-x)*(k-h)+(w-y)*(k-h) = (w-x)*(k-h) by ring,
    normalized_wave q b.distinct,normalized_wave q b.distinct,double_scale b.distinct]
  have he := shared_pair_free hn b v hs
  rw [shared_phase hn v.right hz h,normalized_phase q h k x y] at he
  dsimp only [a]
  calc
    _ = ft q A h + ft q A k * (capWave q (-((k-h)*y)) *
        capWave q ((y-x)*(k-h))) := by rw [← he]; ring
    _ = _ := by ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
