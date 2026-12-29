module

public import Cyc22PaleySixFieldCoordinates
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits.Center
  renaming localKey → twoCoord

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Choice of three normalized frame coordinates indexed by a residue. -/
@[expose] def frame (x : F) : F × F × F :=
  match x.val with
  | 2 => (0,1,2)
  | 3 => (0,1,3)
  | 4 => (0,4,3)
  | 5 => (5,6,3)
  | 6 => (0,6,2)
  | 7 => (7,5,3)
  | 8 => (1,7,3)
  | 9 => (1,10,3)
  | 10 => (10,1,2)
  | _ => (0,0,0)

theorem frames : ∀ x : F, x ≠ 0 → x ≠ 1 →
    (frame x).2.1 ≠ 0 ∧ ((frame x).2.2 = 2 ∨ (frame x).2.2 = 3) ∧
      tri x = arcs (frame x).1 (frame x).2.1 (tri (frame x).2.2) := by
  decide

theorem compose_arcs (p d a b : F) (S : Keys) :
    arcs p d (arcs a b S) = arcs (p+a*d) (b*d) S := by
  unfold arcs
  rw [Finset.image_image]
  have h : (fun x : F => p+(a+x*b)*d) = (fun x => p+a*d+x*(b*d)) := by
    funext x
    ring
  exact congrArg (fun f : F → F => S.image f) h

theorem choose_frame {P : Keys} (hp : P.card = 3) :
    ∃ p d t : F, d ≠ 0 ∧ (t = 2 ∨ t = 3) ∧ P = arcs p d (tri t) := by
  obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩ := Finset.card_eq_three.mp hp
  obtain ⟨h₀,h₁,he⟩ := three_chart hpq hpr hqr
  obtain ⟨hb,ht,hs⟩ := frames _ h₀ h₁
  let f := frame (twoCoord p q r)
  refine ⟨p+f.1*(q-p),f.2.1*(q-p),f.2.2,
    mul_ne_zero hb (sub_ne_zero.mpr hpq.symm),ht,?_⟩
  rw [he,hs,compose_arcs]

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
