module

public import Cyc22PaleyAffineData
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Erase

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem lift_colour {h k : F} {e : Bool} (he : k-h ∈ colour e) (z : F) (c : Bool) :
    (unshift z (colour c)).image (twoLift h k) =
      unshift (twoLift h k z) (colour (c != e)) := by
  rw [← colour_push c e _ he,unshift,unshift,pushed,Finset.image_image,Finset.image_image]
  apply congrArg (fun f : F → F => (colour c).image f)
  funext i
  simp only [Function.comp_apply,twoLift]
  ring

theorem undo_normal {C D : Keys} {h k z l : F} {c e : Bool} (hn : h ≠ k)
    (he : k-h ∈ colour e)
    (b : NormalCompletion (normalKeys h k C) (normalKeys h k D) z l c) :
    NormalCompletion C D (twoLift h k z) (twoLift h k l) (c != e) := by
  obtain ⟨hz,hl,hc,hd⟩ := b
  have hm := congrArg (Finset.image (twoLift h k)) hc
  have hs := congrArg (Finset.image (twoLift h k)) hd
  have ht : ((!c) != e) = (!(c != e)) := by cases c <;> cases e <;> rfl
  rw [lift_normal hn,lift_colour he] at hm
  rw [Finset.image_insert,lift_normal hn,lift_colour he,ht] at hs
  exact ⟨fun t => hz (twoLift_inj hn t),fun t => hl ((mem_normalKeys hn).mpr t),hm,hs⟩

theorem TwoHoles.reverse {C D : Keys} {h k : F} (b : TwoHoles C D h k) :
    TwoHoles C D k h :=
  ⟨b.toTwoKeys,b.distinct.symm,b.missing.trans Finset.erase_right_comm⟩

/-- Lift to the original residues. The second case reverses neither
the orientation of the sign sets nor the unit in the Fourier root. -/
theorem lifted_completion {q : C22ProjectiveRoot} {C D X : Keys} {y : F}
    {A B : Signal} (d : TwoKeys C D) (hx : X.card = 6)
    (v : ChannelsAt q X {y} C D A B) :
    ∃ z l c, TwoHoles C D z l ∧ NormalCompletion C D z l c := by
  obtain ⟨h,k,b⟩ := d.choose
  obtain ⟨e,he⟩ := colour_cover (k-h) (sub_ne_zero.mpr b.distinct.symm)
  rcases physical_completion b hx v with h₁|h₂
  · have r := undo_normal b.distinct he h₁
    rw [lift_second,lift_first] at r
    exact ⟨k,h,_,b.reverse,r⟩
  · have r := undo_normal b.distinct he h₂
    rw [lift_first,lift_second] at r
    exact ⟨h,k,_,b,r⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
