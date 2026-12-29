module

import Cyc22ErasePinNormalize
public import Cyc22EraseSegreCut
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Cyc22EraseObserved

public section

/- A point in a surviving principal overlap recovers its OWN
   original address, not necessarily the index of the window. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped BigOperators Classical
open Transfer Transfer.Residue

attribute [local irreducible] roster

variable {S : Type} [CommRing S] [Algebra ℂ S] {q : ℂ}
variable {F : G → G → S} {coeff : G × G → ℂ} {k : ↥(roster q)}
variable {point p : S →ₐ[ℂ] ℂ}

theorem same_point (gen : Function.Surjective (segreMap F))
    (section_one : reference F coeff = 1)
    (a : SegreRead F k p) (b : SegreRead F k point) : p = point := by
  obtain ⟨ca,cv,rk,_⟩ := (member q k.val.1 k.val.2).mp k.property
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < k.val.1.card by rw [ca]; decide)
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < k.val.2.card by rw [cv]; decide)
  obtain ⟨h,w,line,α,nα,image⟩ := a
  obtain ⟨h',w',other,β,_,image'⟩ := b
  obtain ⟨c,_,left⟩ := RadialBlock.Pin.left_scale ca cv rk line other ⟨i,hi⟩ ⟨l,hl⟩
  obtain ⟨d,_,right⟩ := RadialBlock.Pin.right_scale cv rk line other ⟨l,hl⟩
  have cross (r s : G) : (β*d*c)*p (F r s) = α*point (F r s) := by
    rw [image,image',RadialBlock.Pin.wave_scale q right r,left s]
    ring
  have eqn : β*d*c = α := on_reference section_one cross
  have same (r s : G) : α*p (F r s) = α*point (F r s) := by
    have e := cross r s
    rwa [eqn] at e
  apply AlgHom.ext
  intro x
  exact mul_left_cancel₀ nα (on_all gen same x)

theorem gauge_diagonal {h w : G → ℂ} (c : Choice q k h w) (i : G) :
    project c (varAt (.time i)) * project c (varAt (.first i)) =
      specialize (base c) (radial c) := by
  have eqn : project c (equation c (.time i)) = 0 := by
    change specialize (base c) (intoAfter c (equation c (.time i))) = 0
    rw [killed,map_zero]
  have e : project c (varAt .base) = 0 := by
    change specialize (base c) (base c) = 0
    rw [parameter_zero]
  rw [equation,map_sub,map_mul,map_mul,map_add,map_one,map_mul,
    e,zero_mul,add_zero,mul_one,sub_eq_zero] at eqn
  exact eqn

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
