module

public import Cyc22DigitsLabelCentralFlatJetDuoRecode

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → poles

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- Coverage by the original configuration or its mirror. -/
abbrev BothWays (X Z : DuoPlate) : Prop := Covered X Z ∨ Covered X.mirror Z

theorem BothWays.thenCover {W : DuoPlate} (f : BothWays X Z) (g : Covered Z W) :
    BothWays X W := f.imp (fun h => h.trans g) (fun h => h.trans g)

theorem normalize (q : C22ProjectiveRoot) (hx : X.Cleanly) (he : X.Silent)
    (hr : RowChoice X.y X.t) {r d : F} (hd : d ≠ 0) (hn : X.N = changeKeys r d N) :
    ∃ (z : Fin 4) (u v h k : F), Duo u v h k N ∧ (core z u v h k N).Silent ∧
      BothWays X (core z u v h k N) := by
  obtain ⟨z,ha|ha⟩ := hr
  · obtain ⟨U,V,H,K,hm,hp,hc⟩ := cover_core q hx he hd hn ha
    exact ⟨z,U,V,H,K,hm,hp,.inl hc⟩
  have ht := (mirror_silent q hx).mpr he
  obtain ⟨U,V,H,K,hm,hp,hc⟩ := cover_core q hx.mirror ht hd hn ha
  exact ⟨z,U,V,H,K,hm,hp,.inr hc⟩

/-- The only residual chart freedom is the ordered split
of the original four marked column keys, in pole coordinates. -/
theorem pair_normal (q : C22ProjectiveRoot) (hx : X.Cleanly) (he : X.Silent)
    (hn : X.N.card = 2) :
    ∃ (z : Fin 4) (u v h k : F), Duo u v h k poles ∧ (core z u v h k poles).Silent ∧
      BothWays X (core z u v h k poles) := by
  obtain ⟨r,d,hd,hp⟩ := pole_cover hn
  obtain ⟨A,B,w⟩ := channel q hx he
  have hm := duo_mean hx.1 hx.2.1 hx.2.2 hn w
  have ha := duo_two_apart hx.1 hx.2.1 hx.2.2 hn w
  exact normalize q hx he (row_choice hx.1 hx.2.1 hm ha) hd hp

theorem pair_original {p : Masks} (hp : p ∈ sectorMasks q 3) :
    ∃ (b c : Bool) (z : Fin 4) (u v h k : F) (X : DuoPlate),
      Duo u v h k poles ∧ (core z u v h k poles).Silent ∧
        BothWays X (core z u v h k poles) ∧ X.face b c = p := by
  obtain ⟨X,b,c,hx,he,hn,rfl⟩ := cover_given (.inl rfl) hp
  have hc : X.N.card = 2 := by
    by_contra h
    rw [ite_eq_right h] at hn
    exact (by decide : (4 : Fin 8) ≠ 3) hn
  obtain ⟨z,U,V,H,K,hm,hu,hw⟩ := pair_normal q hx he hc
  exact ⟨b,c,z,U,V,H,K,X,hm,hu,hw,rfl⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
