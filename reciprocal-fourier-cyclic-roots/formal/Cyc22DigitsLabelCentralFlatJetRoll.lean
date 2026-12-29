module

public import Cyc22DigitsLabelCentralFlatJetFrame
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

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

/-- All translations paired with the available slopes of a frame. -/
abbrev routings (e : Bool) := (Finset.univ : Keys) ×ˢ tilts e
/-- Label triple from an affine change of the selected frame. -/
abbrev routed (e : Bool) (p : F × F) := changeThree p.1 p.2 (frame e)
/-- Site sets arising from all allowed placements of a frame. -/
abbrev batch (e : Bool) := (routings e).image (fun p => Sites (routed e p))

theorem routing {e : Bool} {p : F × F} (hp : p ∈ routings e) : p.2 ∈ tilts e :=
  (Finset.mem_product.mp hp).2

theorem routed_inj (e : Bool) :
    Set.InjOn (fun p => Sites (routed e p)) ↑(routings e) := by
  intro p hp t ht he
  have hr := frame_inj (h := p.1) (k := t.1) (routing hp) (routing ht) he
  exact Prod.ext hr.2.1 hr.2.2

theorem batch_apart : Disjoint (batch true) (batch false) := by
  apply Finset.disjoint_left.mpr
  intro Y ht hf
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hf
  exact (by decide : false ≠ true) (frame_inj (h := t.1) (k := p.1)
    (routing ht) (routing hp) he).1

theorem batch_card (e : Bool) : (batch e).card = 11 * (if e then 5 else 10) := by
  rw [batch,Finset.card_image_of_injOn (routed_inj e),routings,
    Finset.card_product,Finset.card_univ,ZMod.card,tilt_size]

theorem batch_subset (e : Bool) : batch e ⊆ trays := by
  intro Y hY
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hY
  exact trays_mem.mpr (three_keys (move_clean p.1 (tilt_ne (routing hp)) (frame_clean e)))

theorem trays_split : batch true ∪ batch false = trays := by
  apply Finset.eq_of_subset_of_card_le (Finset.union_subset (batch_subset _) (batch_subset _))
  rw [Finset.card_union_of_disjoint batch_apart,batch_card,batch_card,
    trays,triplesIn,Finset.card_powersetCard,Finset.card_univ,ZMod.card]; decide

/-- Representation of the label triple by an allowed affine frame. -/
abbrev Framed (y : Labels) := ∃ (e : Bool) (p : F × F), p ∈ routings e ∧ routed e p = y

variable {Y : Keys} {y z : Labels}

theorem frame_exists (hY : Y ∈ trays) : ∃ y, Framed y ∧ Sites y = Y := by
  rw [← trays_split,Finset.mem_union] at hY
  rcases hY with he|he
  · obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp he
    exact ⟨_,⟨true,p,hp,rfl⟩,ep⟩
  · obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp he
    exact ⟨_,⟨false,p,hp,rfl⟩,ep⟩

theorem frame_unique (hy : Framed y) (hz : Framed z) (he : Sites y = Sites z) : y = z := by
  obtain ⟨e,p,hp,rfl⟩ := hy
  obtain ⟨d,t,ht,rfl⟩ := hz
  have hd := (frame_inj (h := p.1) (k := t.1) (routing hp) (routing ht) he).1
  subst d
  exact congrArg (routed e) (routed_inj e hp ht he)

/-- Orient a three-set once, by its unique affine frame.
There is no multiplicity for presentations of that set. -/
@[expose] def pick (Y : Keys) : Labels :=
  if hy : Y ∈ trays then Classical.choose (frame_exists hy) else frame true

theorem pick_spec (hY : Y ∈ trays) : Framed (pick Y) ∧ Sites (pick Y) = Y := by
  rw [pick,dite_eq_left hY]
  exact Classical.choose_spec (frame_exists hY)

theorem pick_frame {e : Bool} {p : F × F} (hp : p ∈ routings e) :
    pick (Sites (routed e p)) = routed e p := by
  have hY := batch_subset e (Finset.mem_image_of_mem (fun s => Sites (routed e s)) hp)
  exact frame_unique (pick_spec hY).1 ⟨e,p,hp,rfl⟩ (pick_spec hY).2

theorem batch_sum (f : Keys → ℤ) (e : Bool) (L : ℤ)
    (h : ∀ p ∈ routings e, f (Sites (routed e p)) = L) :
    (∑ Y ∈ batch e, f Y) = (11 * (if e then 5 else 10) : ℤ) * L := by
  have hs (Y : Keys) (hY : Y ∈ batch e) : f Y = L := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hY
    exact h p hp
  rw [Finset.sum_congr rfl hs,Finset.sum_const,nsmul_eq_mul,batch_card]
  cases e <;> norm_num

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
