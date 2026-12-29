module

public import Cyc22DigitsLabelCentralFlatJetDuoUnface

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

/-- s,a are the row translation and slope; r,d are
independent column parameters. No change to q. -/
abbrev travel (X : DuoPlate) (s a r d : F) : DuoPlate :=
  ⟨changeThree s a X.y,changeThree s a X.t,
    changeKey r d X.u,changeKey r d X.v,changeKey r d X.h,changeKey r d X.k,
    changeKeys r d X.N⟩

variable {r s a d : F}

theorem move_duo (r : F) (hd : d ≠ 0) (m : Duo u v h k N) :
    Duo (changeKey r d u) (changeKey r d v) (changeKey r d h) (changeKey r d k)
      (changeKeys r d N) := by
  have hi := change_inj r hd
  have hc : (changeKeys r d N).card = N.card := Finset.card_image_of_injective _ hi
  exact ⟨hi.ne m.uv,hi.ne m.hk,hi.ne m.uh,hi.ne m.uk,hi.ne m.vh,hi.ne m.vk,
    mt (change_mem r hd).mp m.un,mt (change_mem r hd).mp m.vn,
    mt (change_mem r hd).mp m.hn,mt (change_mem r hd).mp m.kn,
    hc.symm ▸ m.low,hc.symm ▸ m.high⟩

theorem Cleanly.travel (hx : X.Cleanly) (s : F) (ha : a ≠ 0) (r : F) (hd : d ≠ 0) :
    (X.travel s a r d).Cleanly :=
  ⟨move_clean s ha hx.1,move_clean s ha hx.2.1,move_duo r hd hx.2.2⟩

theorem travel_silent (X : DuoPlate) (s : F) (ha : a ≠ 0) (r : F) (hd : d ≠ 0) :
    (X.travel s a r d).Silent ↔ X.Silent :=
  duo_move_iff r hd s ha X.N X.y X.t X.u X.v X.h X.k

theorem travel_size (X : DuoPlate) (s a r : F) (hd : d ≠ 0) :
    (X.travel s a r d).N.card = X.N.card :=
  Finset.card_image_of_injective _ (change_inj r hd)

theorem travel_marks (X : DuoPlate) (s a r d : F) :
    (X.travel s a r d).marks = changeKeys r d X.marks := by
  simp [marks,changeKeys]

theorem travel_gaps (X : DuoPlate) (s a r d : F) :
    (X.travel s a r d).gaps = changeKeys r d X.gaps := by
  simp [gaps,changeKeys]

theorem Same.travel (hs : Same X Z) (s a r d : F) :
    Same (X.travel s a r d) (Z.travel s a r d) := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := hs
  refine ⟨?_,?_,?_,?_,congrArg (changeKeys r d) a₅⟩
  · exact (coordinate_sites s a X.y).trans
      ((congrArg (changeKeys s a) a₁).trans (coordinate_sites s a Z.y).symm)
  · exact (coordinate_sites s a X.t).trans
      ((congrArg (changeKeys s a) a₂).trans (coordinate_sites s a Z.t).symm)
  · rw [travel_marks,travel_marks,a₃]
  · rw [travel_gaps,travel_gaps,a₄]

theorem into_same (X : DuoPlate) : Same X X := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem twice (X : DuoPlate) (s a r d S B R D : F) :
    (X.travel S B R D).travel s a r d =
    X.travel (s+a*S) (a*B) (r+d*R) (d*D) := by
  have he (w g e f x : F) :
      changeKey w g (changeKey e f x) = changeKey (w+g*e) (g*f) x := by
    unfold changeKey
    ring
  have hl : changeKey r d ∘ changeKey R D = changeKey (r+d*R) (d*D) :=
    funext (he r d R D)
  have hh (x : Labels) :
      changeThree s a (changeThree S B x) = changeThree (s+a*S) (a*B) x :=
    funext fun i => he s a S B (x i)
  simp only [travel,changeKeys,Finset.image_image,hl,he,hh]

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
