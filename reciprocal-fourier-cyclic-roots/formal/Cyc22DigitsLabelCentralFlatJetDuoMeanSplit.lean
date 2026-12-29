module

public import Cyc22DigitsLabelCentralFlatJetDuoRegular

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

/-- An intrinsic test on an ordered mask pair: the minority
triple and the omitted majority triple have the same mean. -/
abbrev Common (p : Masks) :=
  ∃ (X : DuoPlate) (b c : Bool), X.Cleanly ∧ X.face b c = p ∧ mean X.t = mean X.y

theorem common_face (hx : X.Cleanly) (b c : Bool) :
    Common (X.face b c) ↔ mean X.t = mean X.y := by
  constructor
  · rintro ⟨Z,i,j,hz,he,hm⟩
    have hp := (unface hx hz he.symm).2.2
    rw [(frame_stats hx.2.1 hz.2.1 hp.2.1).1,(frame_stats hx.1 hz.1 hp.1).1]
    exact hm
  exact fun he => ⟨X,b,c,hx,rfl,he⟩

/-- Sector-four pairs satisfying the common-site condition. -/
@[expose] def regularPairs (q : C22ProjectiveRoot) : Finset Masks := by
  classical
  exact (sectorMasks q 4).filter Common

/-- Sector-four pairs outside the common-site case. -/
@[expose] def shiftedPairs (q : C22ProjectiveRoot) : Finset Masks := by
  classical
  exact (sectorMasks q 4).filter (fun p => ¬ Common p)

variable {p : Masks}

theorem mem_regular : p ∈ regularPairs q ↔ p ∈ sectorMasks q 4 ∧ Common p := by
  classical
  rw [regularPairs,Finset.mem_filter]

theorem mem_shifted : p ∈ shiftedPairs q ↔ p ∈ sectorMasks q 4 ∧ ¬ Common p := by
  classical
  rw [shiftedPairs,Finset.mem_filter]

theorem mean_split (q : C22ProjectiveRoot) :
    (sectorMasks q 4).card = (regularPairs q).card+(shiftedPairs q).card := by
  have hs : sectorMasks q 4 = regularPairs q ∪ shiftedPairs q := by
    ext p
    rw [Finset.mem_union,mem_regular,mem_shifted]
    constructor
    · intro he
      by_cases hp : Common p
      · exact .inl ⟨he,hp⟩
      exact .inr ⟨he,hp⟩
    exact fun he => he.elim And.left And.left
  have hd : Disjoint (regularPairs q) (shiftedPairs q) := by
    apply Finset.disjoint_left.mpr
    exact fun _ ha hb => (mem_shifted.mp hb).2 (mem_regular.mp ha).2
  rw [hs,Finset.card_union_of_disjoint hd]

theorem four_in {p : Masks} (hp : p ∈ sectorMasks q 4) :
    ∃ (X : DuoPlate) (b c : Bool), X.Cleanly ∧ X.Silent ∧ X.N.card = 3 ∧
      X.face b c = p := by
  obtain ⟨X,b,c,hx,he,hn,hp⟩ := cover_given (.inr rfl) hp
  have hh : X.N.card ≠ 2 := fun h => (by decide : (3 : Fin 8) ≠ 4) (by
    rw [ite_eq_left h] at hn
    exact hn)
  have hl := hx.2.2.low
  have hu := hx.2.2.high
  exact ⟨X,b,c,hx,he,by omega,hp⟩

theorem regular_all (q : C22ProjectiveRoot) (hx : X.Cleanly) (he : X.Silent)
    (hc : X.N.card = 3) (hm : mean X.t = mean X.y) : BothWays X upright := by
  obtain ⟨A,B,w⟩ := channel q hx he
  have hd := duo_disjoint hx.1 hx.2.1 hx.2.2 hm w
  have hr := row_choice hx.1 hx.2.1 hm hd
  obtain ⟨z,u,v,h,k,m,hs,hp⟩ :=
    normalize q hx he hr one_ne_zero (show X.N = changeKeys 0 1 X.N by rw [change_same])
  exact hp.thenCover (regular_core q m hc hs)

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
