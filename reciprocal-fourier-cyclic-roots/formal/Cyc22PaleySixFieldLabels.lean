module

public import Cyc22PaleyFourCodes
public import Cyc22PaleySixFieldSynthesis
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

namespace SixField

/-- One plus the index interpreted in the field of eleven elements. -/
@[expose] def step (i : Fin 10) : F := (i.val : F)+1

theorem step_ne : ∀ i, step i ≠ 0 := by decide
theorem step_inj : ∀ i j, step i = step j → i = j := by decide
theorem step_onto : ∀ x : F, x ≠ 0 → ∃ i, step i = x := by decide

/-- Row origin paired with one of ten nonzero steps. -/
abbrev RowLabel := F × Fin 10
/-- Column center with a radius index and parity orientation. -/
abbrev ColLabel := @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.FourRow

/-- Packed row triples at the labelled origin and step. -/
@[expose] def rowMask (r : RowLabel) : Shore :=
  pack (X r.1 (step r.2)) (Y r.1 (step r.2))

/-- Oriented column mask of the labelled five-site set and shorter pair. -/
@[expose] def colMask (s : ColLabel) : Shore :=
  let C := longer s.1 (fourRay s.2.1)
  let D := shorter s.1 (fourRay s.2.1)
  match s.2.2 with
  | true => pack D C
  | false => pack C D

/-- Mask pair decoded from a row and a column label. -/
@[expose] def label (t : RowLabel × ColLabel) : Masks := (rowMask t.1,colMask t.2)

theorem row_sizes (k : F) {l : F} (hl : l ≠ 0) :
    (X k l).card = 3 ∧ (Y k l).card = 3 ∧ (X k l ∪ Y k l).card = 6 := by
  have hx : X k l = arcs k l {0,4,5} := by simp [X,arcs]
  have hy : Y k l = arcs k l {1,2,6} := by simp [Y,arcs]
  have he (S T : Keys) : arcs k l (S ∪ T) = arcs k l S ∪ arcs k l T := by
    unfold arcs
    rw [Finset.image_union]
  rw [hx,hy,← he,arc_card k hl,arc_card k hl,arc_card k hl]
  decide

theorem long_size (z : F) {d : F} (hd : d ≠ 0) : (longer z d).card = 5 := by
  rw [← long_read,arc_card z hd]
  decide

theorem short_size (z : F) (i : Fin 5) : (shorter z (fourRay i)).card = 2 :=
  four_wings_size z i

theorem contained (z d : F) : shorter z d ⊆ longer z d := by
  intro x hx
  simp only [shorter,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl <;> simp [longer]

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
