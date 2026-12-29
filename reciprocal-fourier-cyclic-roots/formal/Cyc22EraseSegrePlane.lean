module

public import Cyc22EraseSegreImage

public section

/- Only the still-unproved finite/gross and interior conditions
   refer to the special algebra; no marked map is an input. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
open scoped BigOperators Classical

attribute [local irreducible] roster

variable {q : ℂ}

/-- Specialization of the common radial coordinate on the moving family. -/
abbrev common (d : Plane) (q : ℂ) := specialize (d.moving q).s (d.moving q).g

/-- Balanced plane with its nonconstant row weight concentrated at zero. -/
@[expose] def anchored (coeff : G × G → ℂ) : Plane where
  μ i := 1 - (if i = 0 then 22 else 0)
  ν _ := 0
  coeff := coeff
  balanced := by
    have card : Fintype.card G = 22 := ZMod.card 22
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const,nsmul_eq_mul,card]

theorem anchor_charge (coeff : G × G → ℂ) (q : ℂ) :
    (anchored coeff).charged q := by
  intro k
  have ca : (A q k).card = 11 := ((member q k.val.1 k.val.2).mp k.property).1
  change (∑ i ∈ A q k, ((1 : ℂ) - (if i = 0 then 22 else 0))) +
    (∑ _j ∈ B q k, (0 : ℂ)) ≠ 0
  rw [Finset.sum_sub_distrib]
  by_cases hz : (0 : G) ∈ A q k
  · norm_num [Finset.sum_const,nsmul_eq_mul,hz,ca]
  · norm_num [Finset.sum_const,nsmul_eq_mul,hz,ca]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
end
