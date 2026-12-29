module

public import Cyc22DigitsLabelCentralFlatJetShadow

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open C22Digits.Center (scale_ne)
variable (q : C22ProjectiveRoot) (b c : Bool) (h : F) (d : Bool)
  {y : Labels} {T : Keys} {r s : F}

theorem column_bill (ht : T.card = 3) (hy : Clean y)
    (hc : Coupled y T) (hr : r ∈ T) (hn : normal y r ≠ 0) :
    lineBin q (pairedRow b T (Sites y),physicalColumn (c,h,d)) = columnBill y r := by
  classical
  have hp := quiet_normal q d hc hr hn
  have ha : act ones (normal y r) = 0 := (axle_kills _ _).1
  have he (x : F) :
      residual q (tone d) y (normal y r) x = 0 ↔ x ∈ normalSet y r := by
    rw [residual,ha,sub_zero,mul_eq_zero,or_iff_right (scale_ne q (tone_ne d)),normal_mem]
  rw [quiet_read b c h ht hy hp (steady_normal q y r) he (slots_complement _),
    ite_eq_left ha]

theorem row_bill (ht : T.card = 3) (hy : Clean y)
    (hn : br (ray y r s) (point y r) ones ≠ 0) (he : ∀ x ∈ T, incident y r s x) :
    lineBin q (pairedRow b T (Sites y),physicalColumn (c,h,d)) = rowBill y r s := by
  classical
  have hp := quiet_secant q d hn he
  have ha : act ones (secantWord q d y r s) ≠ 0 := face_center q d hn
  have hh (x : F) :
      residual q (tone d) y (secantWord q d y r s) x = 0 ↔ x ∈ chord y r s :=
    (secant_read q d hn x).trans chord_mem.symm
  rw [quiet_read b c h ht hy hp (steady_secant q d y r s) hh (slots_complement _),
    ite_eq_right ha,ray_slots q d hn]

theorem column_not_live (ht : T.card = 3) (hy : Clean y) (hc : Coupled y T) :
    lineBin q (pairedRow b T (Sites y),physicalColumn (c,h,d)) ≠ (0,0) := by
  obtain ⟨r,hr,hn⟩ := anchor hy ht
  rw [column_bill q b c h d ht hy hc hr hn]
  exact fun e => Nat.one_ne_zero (congrArg Prod.snd e)

/-- The actual simultaneous complement changes both majorities,
and exchanges the roles of Y and T. -/
theorem full_no_joint (ht : T.card = 3) (hy : Clean y)
    (hm : (pairedRow b T (Sites y),physicalColumn (c,h,d)) ∈ sectorMasks q 2) :
    ¬Joint q (pairedRow b T (Sites y),physicalColumn (c,h,d)) := by
  intro hj
  rcases (geometric_gate q d b c h hy ht).mp hm with hc|hs
  · exact column_not_live q b c h d ht hy hc hj.1.2.2
  · obtain ⟨t,hk,rfl⟩ := pack_three ht
    have he := line_swap (secant_line hs)
    have hz := hj.2.2.2
    change lineBin q ((pairedRow b (Sites t) (Sites y))ᶜ,
      (physicalColumn (c,h,d))ᶜ) = (0,0) at hz
    rw [paired_swap,physical_flip] at hz
    exact column_not_live q (!b) (!c) h d (three_keys hy) hk he hz

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
