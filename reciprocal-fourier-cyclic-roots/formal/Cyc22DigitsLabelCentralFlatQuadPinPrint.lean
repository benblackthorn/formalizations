module

public import Cyc22DigitsLabelCentralFlatQuadHPath
import Mathlib.Data.Finset.Prod

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Card, affine parameters and orientation data for a pinned grid. -/
abbrev PinForm (i : Fin 4) := Fin (nCard i) × (F × F) × Bool × Bool × F × F
/-- Row orientation together with a pinned column code. -/
abbrev pinFace := (Finset.univ : Finset Bool) ×ˢ pinCodes
/-- Card choices combined with permitted affine cuts and pin orientations. -/
abbrev pinForms (i : Fin 4) : Finset (PinForm i) :=
  Finset.univ ×ˢ (cuts i ×ˢ pinFace)

/-- Pinned grid decoded from the given form. -/
abbrev sealD (i : Fin 4) (p : PinForm i) : Masks :=
  Dgrid p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 p.2.1.1 p.2.1.2 i p.1

/-- Image of the pinned forms for a single representative. -/
abbrev pinPrints (i : Fin 4) : Finset Masks := (pinForms i).image (sealD i)
/-- Union of the pinned mask images over all representatives. -/
def carriersD : Finset Masks := Finset.univ.biUnion pinPrints

attribute [local irreducible] carriersD

theorem carriersD_eq : carriersD = Finset.univ.biUnion pinPrints := by rw [carriersD]

/-- Opposite masks obtained from the pinned carrier family. -/
abbrev carriersH : Finset Masks := carriersD.image other

theorem pinForm_mem {i : Fin 4} {p : PinForm i} :
    p ∈ pinForms i ↔ p.2.1.2 ∈ slopes (shapeIndex i) ∧ p.2.2.2.2.1 ≠ p.2.2.2.2.2 := by
  obtain ⟨j,⟨r,a⟩,b,c,h,k⟩ := p
  simp only [pinForms,cuts,pinFace,pinCodes,Finset.mem_product,Finset.mem_univ,true_and,
    double_mem]

theorem carriersD_mem {p : Masks} :
    p ∈ carriersD ↔ ∃ (i : Fin 4) (r a : F) (j : Fin (nCard i)) (b c : Bool)
      (h k : F), a ∈ slopes (shapeIndex i) ∧ h ≠ k ∧ Dgrid b c h k r a i j = p := by
  rw [carriersD,Finset.mem_biUnion]
  constructor
  · rintro ⟨i,_,hm⟩
    obtain ⟨⟨j,⟨r,a⟩,b,c,h,k⟩,hp,he⟩ := Finset.mem_image.mp hm
    exact ⟨i,r,a,j,b,c,h,k,(pinForm_mem.mp hp).1,(pinForm_mem.mp hp).2,he⟩
  rintro ⟨i,r,a,j,b,c,h,k,ha,hn,he⟩
  exact ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
    ⟨(j,(r,a),b,c,h,k),pinForm_mem.mpr ⟨ha,hn⟩,he⟩⟩

theorem measuredD (q : C22ProjectiveRoot) {p : Masks} :
    p ∈ carriersD ↔ p ∈ sectorMasks q 6 ∧ p.2 ∈ pinsC := by
  rw [carriersD_mem]
  constructor
  · rintro ⟨i,r,a,j,b,c,h,k,ha,hn,rfl⟩
    exact ⟨(card_double q b c hn r (slope_unit ha) i j).1,
      Finset.mem_image.mpr ⟨(c,h,k),pin_mem.mpr hn,rfl⟩⟩
  obtain ⟨U,V⟩ := p
  rintro ⟨hp,hc⟩
  obtain ⟨⟨c,h,k⟩,hn,he⟩ := Finset.mem_image.mp hc
  change pinC c h k = V at he
  subst V
  obtain ⟨b,i,r,a,j,ha,hj⟩ := (Dgrid_iff (pin_mem.mp hn)).mp hp
  exact ⟨i,r,a,j,b,c,h,k,ha,pin_mem.mp hn,hj⟩

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
