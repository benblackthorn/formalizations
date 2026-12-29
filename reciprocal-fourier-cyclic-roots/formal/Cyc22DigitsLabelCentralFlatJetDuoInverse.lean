module

public import Cyc22DigitsLabelCentralFlatJetDuoListed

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

variable {z : Fin 4} {a d : F}

theorem travel_of_id (X : DuoPlate) : X.travel 0 1 0 1 = X := by
  have he (t : Labels) : changeThree 0 1 t = t := by funext i; simp [changeThree,changeKey]
  simp only [travel,he,change_same,changeKey,one_mul,zero_add]

theorem undo (X : DuoPlate) (s : F) (ha : a ≠ 0) (r : F) (hd : d ≠ 0) :
    (X.travel s a r d).travel (-(a⁻¹*s)) a⁻¹ (-(d⁻¹*r)) d⁻¹ = X := by
  rw [twice,neg_add_cancel,neg_add_cancel,inv_mul_cancel₀ ha,inv_mul_cancel₀ hd,travel_of_id]

theorem Covered.symm (f : Covered X Z) : Covered Z X := by
  obtain ⟨s,a,r,d,ha,hd,hx⟩ := f
  have hp := hx.travel (-(a⁻¹*s)) a⁻¹ (-(d⁻¹*r)) d⁻¹
  rw [undo Z s ha r hd] at hp
  exact ⟨_,_,_,_,inv_ne_zero ha,inv_ne_zero hd,hp.symm⟩

theorem travel_covers (X : DuoPlate) (s : F) (ha : a ≠ 0) (r : F) (hd : d ≠ 0) :
    Covered (X.travel s a r d) X :=
  ⟨s,a,r,d,ha,hd,into_same _⟩

theorem rekeyed (z : Fin 4) (u v h k r d : F) (N : Keys) :
    (core z u v h k N).travel 0 1 r d =
      core z (changeKey r d u) (changeKey r d v) (changeKey r d h) (changeKey r d k)
        (changeKeys r d N) := by
  have he (t : Labels) : changeThree 0 1 t = t := by funext i; simp [changeThree,changeKey]
  simp only [travel,core,he]

theorem rekey_column (r : F) (hd : d ≠ 0)
    (hs : (core z u v h k N).Silent) :
    (core z (changeKey r d u) (changeKey r d v) (changeKey r d h) (changeKey r d k)
      (changeKeys r d N)).Silent ∧
    Covered (core z u v h k N)
      (core z (changeKey r d u) (changeKey r d v) (changeKey r d h) (changeKey r d k)
        (changeKeys r d N)) := by
  rw [← rekeyed]
  exact ⟨(travel_silent _ 0 one_ne_zero r hd).mpr hs,
    (travel_covers _ 0 one_ne_zero r hd).symm⟩

theorem start_poles (huv : u ≠ v) :
    ∃ r d : F, d ≠ 0 ∧ changeKey r d u = 1 ∧ changeKey r d v = -1 := by
  let d : F := 2/(u-v)
  have hn := sub_ne_zero.mpr huv
  have hv : d*(u-v) = 2 := div_mul_cancel₀ _ hn
  refine ⟨1-d*u,d,div_ne_zero (by decide) hn,?_,?_⟩
  · unfold changeKey; ring
  calc
    _ = 1-d*(u-v) := by unfold changeKey; ring
    _ = -1 := by rw [hv]; ring

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
