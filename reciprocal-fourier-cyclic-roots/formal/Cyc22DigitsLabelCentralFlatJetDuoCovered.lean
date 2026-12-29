module

public import Cyc22DigitsLabelCentralFlatJetDuoTravel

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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- X is a placement of Z. Parities are not absorbed by
the two affine maps and stay explicit in face. -/
abbrev Covered (X Z : DuoPlate) : Prop :=
  ∃ s a r d : F, a ≠ 0 ∧ d ≠ 0 ∧ Same X (Z.travel s a r d)

theorem Covered.trans {W : DuoPlate} (f : Covered X Z) (g : Covered Z W) :
    Covered X W := by
  obtain ⟨s,a,r,d,ha,hd,hx⟩ := f
  obtain ⟨S,B,R,D,hB,hD,hz⟩ := g
  refine ⟨s+a*S,a*B,r+d*R,d*D,mul_ne_zero ha hB,mul_ne_zero hd hD,?_⟩
  rw [← twice]
  exact hx.trans (hz.travel s a r d)

theorem Covered.mirror (f : Covered X Z) : Covered X.mirror Z.mirror := by
  obtain ⟨s,a,r,d,ha,hd,hx⟩ := f
  exact ⟨s,a,r,d,ha,hd,hx.mirror⟩

theorem Covered.quiet (f : Covered X Z) (q : C22ProjectiveRoot)
    (hx : X.Cleanly) (hz : Z.Cleanly) : X.Silent ↔ Z.Silent := by
  obtain ⟨s,a,r,d,ha,hd,h⟩ := f
  exact (h.silent q hx (hz.travel s ha r hd)).trans (travel_silent Z s ha r hd)

theorem Same.cover (hs : Same X Z) : Covered X Z := by
  refine ⟨0,1,0,1,one_ne_zero,one_ne_zero,?_⟩
  have ht : Z.travel 0 1 0 1 = Z := by
    have he (t : Labels) : changeThree 0 1 t = t := by funext i; simp [changeThree,changeKey]
    simp only [DuoPlate.travel,he,change_same,changeKey,one_mul,zero_add]
  rw [ht]
  exact hs

theorem cover_given {p : Masks} {i' : Fin 8} (hi : i' = 3 ∨ i' = 4)
    (hp : p ∈ sectorMasks q i') :
    ∃ (X : DuoPlate) (b c : Bool), X.Cleanly ∧ X.Silent ∧
      (if X.N.card = 2 then (3 : Fin 8) else 4) = i' ∧ X.face b c = p := by
  obtain ⟨U,V⟩ := p
  obtain ⟨b,c,y,t,u,v,h,k,N,A,B,hy,ht,m,rfl,rfl,_⟩ := duo_labels hi hp
  let X : DuoPlate := ⟨y,t,u,v,h,k,N⟩
  have hs : X.Cleanly := ⟨hy,ht,m⟩
  obtain ⟨hr,hg⟩ := (gate q b c hs i').mp hp
  exact ⟨X,b,c,hs,hr,hg,rfl⟩

theorem channel (q : C22ProjectiveRoot) (hs : X.Cleanly) (hp : X.Silent) :
    ∃ A B, DuoAt q X.y X.t X.u X.v X.h X.k X.N A B := by
  have hr := (rank X q true true hs).mpr hp
  have hu := (three_data true (three_keys hs.2.1) (three_keys hs.1)).1
  have hv := (hs.2.2.data true).1
  exact (channels_iff hu hv (duo_fits true true hs.1 hs.2.1 hs.2.2)
    (place_sides true _ _) (place_sides true _ _)).mp hr

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
