module

public import Cyc22PaleyBandEightFifthRays
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

variable {z w d e : F}

theorem hollow_total (z : F) (hd : d ≠ 0) :
    (∑ t ∈ move z (hollow d), t) = 3*z := by
  have hi : Function.Injective (fun t : F => z+t) := fun _ _ h => add_left_cancel h
  rw [move,Finset.sum_image hi.injOn,hollow_sum hd]
  ring

theorem ink_total (hd : d ≠ 0) : (∑ t ∈ ink d, t) = 6*d := by
  rw [ink,hollow_total _ hd]
  ring

theorem skew_recover (hd : d ≠ 0) (he : e ≠ 0)
    (hh : move z (hollow d) = move w (hollow e))
    (hn : move z (ink d) = move w (ink e)) : z = w ∧ d = e := by
  have hu := hollow_total z hd
  rw [hh,hollow_total w he] at hu
  have hz : z = w := mul_left_cancel₀ (show (3:F) ≠ 0 by decide) hu.symm
  subst w
  have hv := ink_total hd
  rw [move_inj hn,ink_total he] at hv
  exact ⟨rfl,mul_left_cancel₀ (show (6:F) ≠ 0 by decide) hv.symm⟩

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
