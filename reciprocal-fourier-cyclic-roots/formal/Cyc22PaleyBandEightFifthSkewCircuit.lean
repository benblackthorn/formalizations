module

public import Cyc22PaleyBandEightFifthTransform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image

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

variable (q : C22ProjectiveRoot) (x d : F)

theorem odd_sum :
    tripleOdd q x d (4*d)+tripleOdd q x d (3*d)+tripleOdd q x d (-d) = 0 := by
  unfold tripleOdd
  rw [show 4*d-2*d=2*d by ring,show 4*d-d=3*d by ring,
    show 4*d- -(3*d)=7*d by ring,show 3*d-2*d=d by ring,
    show 3*d-d=2*d by ring,show 3*d- -(3*d)=6*d by ring,
    show -d-2*d= -(3*d) by ring,show -d-d= -(2*d) by ring,
    show -d- -(3*d)=2*d by ring,six_flip,seven_flip,
    odd_flip q x (5*d),odd_flip q x (4*d),odd_flip q x (3*d),odd_flip q x (2*d)]
  linear_combination oddPart q x (2*d)*odd_bracket q x d

variable {x d}

theorem hollow_sum {A : Type} [AddCommMonoid A] (hd : d ≠ 0) (f : F → A) :
    (∑ k ∈ hollow d, f k) = f (2*d) + f d + f (-(3*d)) := by
  obtain ⟨ha,hb,hc⟩ := hollow_unique hd
  rw [hollow,Finset.sum_insert (by simp [ha,hb] : 2*d ∉ ({d,-(3*d)} : Keys)),
    Finset.sum_insert (by simp [hc] : d ∉ ({-(3*d)} : Keys)),
    Finset.sum_singleton,add_assoc]

theorem ink_zero (x : F) (hd : d ≠ 0) :
    (∑ t ∈ ink d, ft q (skewLine q x d) t) = 0 := by
  have hi : Function.Injective (fun t : F => 2*d+t) := fun _ _ h => add_left_cancel h
  rw [ink,move,Finset.sum_image hi.injOn,hollow_sum hd,
    show 2*d+2*d=4*d by ring,show 2*d+d=3*d by ring,show 2*d+ -(3*d)= -d by ring]
  simp only [skew_ft]
  exact odd_sum q x d

/-- The fourth frequency is live before any inverse interpolation.
The same root q and original minus signs are used on both sides. -/
theorem skew_circuit (hx : x ≠ 0) (hd : d ≠ 0) :
    Circuit q (paired x) (hollow d) (ink d) := by
  have hk : (paired x).card = (hollow d).card+1 := by rw [paired_card hx,hollow_card hd]
  have ha : Within (paired x) (skewLine q x d) :=
    line_within x (amplitude q x d) (amplitude q (-x) d)
  have hl : skewLine q x d ≠ 0 := line_live hx (amplitude q x d) (amplitude q (-x) d)
  exact (circuit_iff hk ha (skew_zeros q x d) hl).mpr (ink_zero q x hd)

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
