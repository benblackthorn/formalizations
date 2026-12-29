module

public import Cyc22PaleySixFieldQuintic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Triple at a center and its translates by four and five steps. -/
@[expose] def X (k l : F) : Keys := {k,k+4*l,k+5*l}
/-- Triple translated from the first, second and sixth multiples of the step. -/
@[expose] def Y (k l : F) : Keys := {k+l,k+2*l,k+6*l}
/-- Five residues at the center and opposite offsets of one and three steps. -/
@[expose] def longer (z d : F) : Keys := {z,z+d,z-d,z+3*d,z-3*d}
/-- Two residues one step on either side of the center. -/
@[expose] def shorter (z d : F) : Keys := {z+d,z-d}

theorem affine_inj (k : F) {l : F} (hl : l ≠ 0) :
    Function.Injective (fun x => k+x*l) := fun _ _ e => mul_right_cancel₀ hl (add_left_cancel e)

theorem five_map (r : Five) (g : F → F) : (r.map g).keys = r.keys.image g := by
  simp only [Five.map,Five.keys,Finset.image_insert,Finset.image_singleton]

theorem list_keys {C : Keys} (hc : C.card = 5) : ∃ r : Five, C = r.keys := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  have he : (C.erase a).card = 4 := by rw [Finset.card_erase_of_mem ha,hc]
  obtain ⟨b,c,d,e,_,_,_,_,_,_,hs⟩ := Finset.card_eq_four.mp he
  refine ⟨⟨a,b,c,d,e⟩,?_⟩
  change C = insert a ({b,c,d,e} : Keys)
  rw [← hs,Finset.insert_erase ha]

theorem coordinates {C : Keys} {d : F} (z : F) (hd : d ≠ 0) (hc : C.card = 5) :
    ∃ r : Five, r.keys.card = 5 ∧ C = r.keys.image (fun x => z+x*d) := by
  obtain ⟨u,rfl⟩ := list_keys hc
  let g := fun x => (x-z)/d
  have he (x : F) : z+g x*d = x := by rw [show g x = (x-z)/d from rfl,div_mul_cancel₀ _ hd]; ring
  have hi : Function.Injective g := fun x y eq => (he x).symm.trans (by rw [eq,he])
  refine ⟨u.map g,?_,?_⟩
  · rw [five_map,Finset.card_image_of_injective _ hi,hc]
  · rw [five_map,Finset.image_image]
    simp [Function.comp_def,he]

theorem longer_read (z d : F) :
    Five.normC.image (fun x => z+x*d) = longer z d := by
  simp [Five.normC,longer,sub_eq_add_neg]

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
