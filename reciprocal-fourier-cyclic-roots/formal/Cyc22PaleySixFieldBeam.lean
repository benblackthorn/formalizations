module

public import Cyc22PaleySixFieldSymmetry
public import Cyc22PaleySixFieldShell
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Five-site amplitude evaluated at the shifted argument. -/
@[expose] def beam (q : C22ProjectiveRoot) (A : Signal) (h w x : F) : ℂ :=
  fiveAmp q A h (x+w)

/-- Probe evaluated at the center plus a scaled radius. -/
@[expose] def sample (q : C22ProjectiveRoot) (A : Signal) (h d w r : F) : ℂ :=
  probe q A h w (h+r*d)

theorem sample_sum {A : Signal} {M : Keys} (ha : Within M A)
    (q : C22ProjectiveRoot) (h d w r : F) :
    sample q A h d w r =
      ∑ x ∈ recentre w M, beam q A h w x * capWave q (r*(d*x)) := by
  rw [sample,five_probe_sum q ha,recentre,Finset.sum_image (five_shift_cancel w).injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [beam,sub_add_cancel,add_sub_cancel_left,mul_assoc]

theorem sample_five {A : Signal} {M : Keys} {w a b : F} (ha : Within M A)
    (hs : Separate a b) (he : recentre w M = {0,a,-a,b,-b})
    (q : C22ProjectiveRoot) (h d r : F) :
    sample q A h d w r =
      beam q A h w 0 + beam q A h w a * capWave q (r*(d*a)) +
      beam q A h w (-a) * capWave q (-(r*(d*a))) +
      beam q A h w b * capWave q (r*(d*b)) +
      beam q A h w (-b) * capWave q (-(r*(d*b))) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := separate_sites a b hs
  rw [sample_sum ha,he,Finset.sum_insert h₀,Finset.sum_insert h₁,
    Finset.sum_insert h₂,Finset.sum_insert h₃,Finset.sum_singleton]
  simp only [mul_zero,capWave_zero,mul_one,mul_neg]
  ring

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
