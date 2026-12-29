module

public import Cyc22DigitsLabelCentralFlatBadRadius
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- One representative from each generic two-chart orbit.
The split and the witnesses below do not use a total count. -/
@[expose] def stem (i : Fin 6) : Keys :=
  match i.val with
  | 0 => {2,5}
  | 1 => {2,7}
  | 2 => {4,7,8}
  | 3 => {8,2,6}
  | 4 => {8,10,6}
  | _ => {4,2,10,3}

/-- Four symmetric residues at two, five, seven and ten. -/
abbrev symmetricFour : Keys := {2,5,7,10}

/-- Equality of two residue sets up to reflection about one half. -/
abbrev SameOrbit (C D : Keys) := C = D ∨ C = reflected D
/-- Reflection class represented by one of the six stems. -/
abbrev GenericChart (C : Keys) := ∃ i : Fin 6, SameOrbit C (stem i)
/-- Generic charts together with the permitted exceptional shapes. -/
abbrev Eligible (C : Keys) :=
  GenericChart C ∨ C = symmetricFour ∨ SameOrbit C punctured
/-- Reflection classes of the excluded shapes. -/
abbrev Barred (C : Keys) :=
  SameOrbit C barredSquare ∨ SameOrbit C barredEnd ∨ SameOrbit C barredUnit

theorem SameOrbit.transport {C D : Keys} (q : C22ProjectiveRoot) (h : SameOrbit C D) :
    HasPair C ↔ HasPair D := by
  rcases h with e|e
  · rw [e]
  · rw [e,reflected_pair q]

theorem no_barred {C : Keys} (q : C22ProjectiveRoot) (hh : Barred C) : ¬HasPair C := by
  rcases hh with h|h|h
  · exact fun hp => bad_square ((h.transport q).mp hp)
  · exact fun hp => bad_end ((h.transport q).mp hp)
  · exact fun hp => bad_unit ((h.transport q).mp hp)

theorem pick_one {A : Keys} {x y : F} (h : A ⊆ ({x,y} : Keys)) (hc : A.card = 1) :
    A = {x} ∨ A = {y} := by
  obtain ⟨z,he⟩ := Finset.card_eq_one.mp hc
  have hz : z ∈ ({x,y} : Keys) := h (by rw [he]; exact Finset.mem_singleton_self _)
  rw [he]
  rcases Finset.mem_insert.mp hz with h₁|h₂
  · exact .inl (by rw [h₁])
  · exact .inr (by rw [Finset.mem_singleton.mp h₂])

theorem take_all {A B : Keys} {n : ℕ} (h : A ⊆ B) (ha : A.card = n) (hb : B.card = n) :
    A = B :=
  Finset.eq_of_subset_of_card_le h (hb.trans ha.symm).le

/-- Combined collection of eligible and barred charts. -/
abbrev Cut (C : Keys) := Eligible C ∨ Barred C

theorem in_stem {C : Keys} (i : Fin 6) (h : SameOrbit C (stem i)) : Cut C :=
  .inl (.inl ⟨i,h⟩)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
