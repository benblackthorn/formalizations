module

public import Cyc22PaleyBandSixLabels
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

theorem crown_inj : Function.Injective crown := by
  rintro ⟨z,b,t⟩ ⟨w,c,s⟩ h
  simp only [crown] at h
  obtain ⟨ha,hw,rfl⟩ := facing_eq
    (by rw [crowns_count z t.property.ne,Finset.card_singleton]; decide)
    (by rw [crowns_count w s.property.ne,Finset.card_singleton]; decide) h
  have he : z = w := Finset.singleton_inj.mp hw
  subst w
  obtain ⟨hi,hj⟩ := recover_crown t.property s.property ha
  have ht : t = s := Subtype.ext (Prod.ext hi hj)
  rw [ht]

theorem brace_inj : Function.Injective brace := by
  rintro ⟨z,b,t,l⟩ ⟨w,c,s,m⟩ h
  simp only [brace] at h
  obtain ⟨ha,hw,rfl⟩ := facing_eq
    (by rw [arms_count z t.property.ne,four_wings_size]; decide)
    (by rw [arms_count w s.property.ne,four_wings_size]; decide) h
  obtain ⟨rfl,rfl⟩ := four_wings_unique hw
  obtain ⟨hi,hj⟩ := recover_arms t.property s.property ha
  have ht : t = s := Subtype.ext (Prod.ext hi hj)
  rw [ht]

theorem shelf_inj : Function.Injective shelf := by
  rintro ⟨z,b,⟨t,l⟩⟩ ⟨w,c,⟨s,m⟩⟩ h
  have he : brace (z,b,t,l.val) = brace (w,c,s,m.val) := h
  have eq := brace_inj he
  obtain ⟨rfl,hpair⟩ := Prod.mk.inj eq
  obtain ⟨rfl,hcoords⟩ := Prod.mk.inj hpair
  obtain ⟨ht,hl⟩ := Prod.mk.inj hcoords
  subst s
  have hm : l = m := Subtype.ext hl
  rw [hm]

theorem heart_inj : Function.Injective heart := by
  rintro ⟨z,t⟩ ⟨w,s⟩ h
  simp only [heart] at h
  obtain ⟨rfl,hi,hj⟩ := recover_triples h
  have ht : t = s := Subtype.ext (Prod.ext hi hj)
  rw [ht]

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
