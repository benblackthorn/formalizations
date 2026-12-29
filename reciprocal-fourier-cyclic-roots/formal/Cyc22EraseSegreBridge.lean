module

import Cyc22ErasePinNormalize
public import Cyc22EraseSegreFinalPlane

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical
open Transfer Transfer.Residue

attribute [local irreducible] roster

variable {q : ℂ} {d D : Plane}
variable {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]

theorem read_ref (p : R →ₐ[ℂ] T) (F : G → G → R) (coeff : G × G → ℂ) :
    p (reference F coeff) = reference (fun i j => p (F i j)) coeff := by
  simp only [reference,map_sum,map_mul,p.commutes]

/-- The denominator supplied by D is nonzero even at a boundary
    observed on a different affine section d. -/
theorem lit_at_mark (lit : D.visible q) (p : d.Special q →ₐ[ℂ] ℂ)
    {k : ↥(roster q)} (seen : SegreRead (d.F q) k p) :
    p (reference (d.F q) D.coeff) ≠ 0 := by
  obtain ⟨ca,cv,rk,_⟩ := (member q k.val.1 k.val.2).mp k.property
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < k.val.1.card by rw [ca]; decide)
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < k.val.2.card by rw [cv]; decide)
  obtain ⟨h,w,line,α,nα,image⟩ := seen
  obtain ⟨h',w',other,nz⟩ := lit k
  obtain ⟨c,_,left⟩ := RadialBlock.Pin.left_scale ca cv rk line other ⟨i,hi⟩ ⟨l,hl⟩
  obtain ⟨b,_,right⟩ := RadialBlock.Pin.right_scale cv rk line other ⟨l,hl⟩
  have cross (r s : G) : (b*c)*p (d.F q r s) = α*sheet q h' w' r s := by
    rw [image,sheet,RadialBlock.Pin.wave_scale q right r,left s]
    ring
  have weight : (b*c)*p (reference (d.F q) D.coeff) =
      α*reference (sheet q h' w') D.coeff := by
    rw [read_ref,reference,reference,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [mul_left_comm (b*c),cross]
    exact mul_left_comm _ α _
  intro zero
  rw [zero,mul_zero] at weight
  exact mul_ne_zero nα nz weight.symm

theorem lit_inside (ex : exposed D q) (p : d.Special q →ₐ[ℂ] ℂ)
    (hg : p (d.common q) ≠ 0) : p (reference (d.F q) D.coeff) ≠ 0 := by
  let u := (p (d.common q))⁻¹
  obtain ⟨f,_,_,_,prod⟩ := chart_pull (d := d) p u (inv_mul_cancel₀ hg)
  have weight : f (value D q) = u * p (reference (d.F q) D.coeff) := by
    rw [map_value,read_ref,sectionValue,reference,reference,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [Function.comp_apply,Function.comp_apply,prod,mul_left_comm]
  obtain ⟨v,hv⟩ := ex
  intro zero
  have bad := congrArg f hv
  change f (v * value D q) = f 1 at bad
  rw [map_mul,weight,zero,mul_zero,mul_zero,map_one] at bad
  exact zero_ne_one bad

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
