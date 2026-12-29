module

public import Cyc22DigitsLabelCentralFlatJetSwap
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

/-- Coordinate vector at the specified complex vector slot. -/
abbrev basisSlot (i : Fin 3) : Vec ℂ := fun j => if i = j then 1 else 0

/-- Sites whose signed points are orthogonal to the chosen normal. -/
@[expose] def normalSet (y : Labels) (r : F) : Keys := by
  classical
  exact Finset.univ.filter fun x => act (point y x) (normal y r) = 0

/-- Set of sites incident with the line through the two marked points. -/
@[expose] def chord (y : Labels) (r s : F) : Keys := by
  classical
  exact Finset.univ.filter (incident y r s)

/-- Coordinate axes not parallel to the supplied ray. -/
@[expose] def raySlots (l : Vec ℂ) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter fun i => axle l (basisSlot i) ≠ 0

variable {y : Labels} {r s x : F}

theorem normal_mem :
    x ∈ normalSet y r ↔ act (point y x) (normal y r) = 0 := by
  classical
  simp only [normalSet,Finset.mem_filter,Finset.mem_univ,true_and]

theorem chord_mem : x ∈ chord y r s ↔ incident y r s x := by
  classical
  simp only [chord,Finset.mem_filter,Finset.mem_univ,true_and]

theorem slot_eval (z : Vec ℂ) (i : Fin 3) : act (basisSlot i) z = z i := by
  fin_cases i <;> simp [basisSlot,act]

theorem real_slot (i : Fin 3) : Solid (basisSlot i) := by
  intro j
  by_cases h : i = j <;> simp [basisSlot,h]

theorem ray_slots (q : C22ProjectiveRoot) (d : Bool)
    (hn : br (ray y r s) (point y r) ones ≠ 0) :
    activeSlots (secantWord q d y r s) = raySlots (ray y r s) := by
  classical
  ext i
  rw [slot_mem,raySlots,Finset.mem_filter,and_iff_right (Finset.mem_univ _),
    ← slot_eval (secantWord q d y r s) i]
  exact not_congr
    (face_parallel q d (real_slot i) (solid_ray y r s) (solid_point y r) hn)

theorem slots_complement (S : Finset (Fin 3)) : S.card + (3-S.card) = 3 := by
  have h := Finset.card_le_univ S
  rw [Fintype.card_fin] at h
  omega

/-- Column bin determined by the normal fibre size and active slots. -/
abbrev columnBill (y : Labels) (r : F) : ℕ × ℕ :=
  ((normalSet y r).card - 3 + (3-(activeSlots (normal y r)).card),1)

/-- Row bin determined by the chord length and ray slots. -/
abbrev rowBill (y : Labels) (r s : F) : ℕ × ℕ :=
  ((chord y r s).card - 3 + (3-(raySlots (ray y r s)).card),0)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
