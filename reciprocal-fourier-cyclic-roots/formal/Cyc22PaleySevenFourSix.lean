module

import Cyc22PaleySixFieldCommon
public import Cyc22PaleySevenFourPhysical
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

/-- Six distinct sites will be carried by a cardinal guard. -/
structure Six where
  /-- Sixth residue adjoined to the five-site record. -/
  x : F
  /-- Five-site record underlying the six-site configuration. -/
  v : Five

namespace Six

variable (r : Six)

/-- Residue set obtained by adjoining the sixth site. -/
@[expose] def sites : Keys := insert r.x r.v.keys

/-- Apply a residue map to all six labelled sites. -/
@[expose] def map (g : F → F) : Six := ⟨g r.x,r.v.map g⟩

theorem map_sites (g : F → F) : (r.map g).sites = r.sites.image g := by
  rw [sites,map,five_map,sites,Finset.image_insert]

theorem list_sites {C : Keys} (hc : C.card = 6) : ∃ r : Six, C = r.sites := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  have he : (C.erase x).card = 5 := by rw [Finset.card_erase_of_mem hx,hc]
  obtain ⟨v,hv⟩ := list_keys he
  refine ⟨⟨x,v⟩,?_⟩
  change C = insert x v.keys
  rw [← hv,Finset.insert_erase hx]

theorem actual_frame {C : Keys} {d : F} (z : F) (hd : d ≠ 0) (hc : C.card = 6) :
    ∃ r : Six, r.sites.card = 6 ∧ C = arcs z d r.sites := by
  obtain ⟨u,rfl⟩ := list_sites hc
  let g := fun x => (x-z)/d
  have he (x : F) : z+g x*d = x := by rw [show g x = (x-z)/d from rfl,div_mul_cancel₀ _ hd]; ring
  have hi : Function.Injective g := fun x y eq => (he x).symm.trans (by rw [eq,he])
  refine ⟨u.map g,?_,?_⟩
  · rw [map_sites,Finset.card_image_of_injective _ hi,hc]
  · rw [arcs,map_sites,Finset.image_image]
    simp [Function.comp_def,he]

/-- Subtract the shift and multiply by the scale at each site. -/
@[expose] def shift (t s : F) := r.map (fun u => t*(u-s))

theorem shift_size {t : F} (ht : t ≠ 0) (s : F) :
    (r.shift t s).sites.card = r.sites.card := by
  rw [shift,map_sites]
  apply Finset.card_image_of_injective
  intro a b h
  have e : a-s = b-s := mul_left_cancel₀ ht h
  rw [sub_eq_add_neg,sub_eq_add_neg] at e
  exact add_right_cancel e

end Six

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
