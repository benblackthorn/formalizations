module

public import Cyc22PlaneTripleCover
public import Mathlib.Data.Fin.VecNotation

/-! Abstract slots: three distinct borders and eight distinct interior copies. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- A ticket distinguishes copies even when their integer points coincide. -/
abbrev Ticket := Fin 3 ⊕ Fin 8

/-- Three border labels in cyclic order. -/
@[expose] def cyclicRim : Fin 3 → Point :=
  ![⟨0, 1, -1⟩, ⟨-1, 0, 1⟩, ⟨1, -1, 0⟩]

/-- Three border labels in source-to-sink order. -/
@[expose] def sourceRim : Fin 3 → Point :=
  ![⟨0, 1, 1⟩, ⟨-1, 0, 1⟩, ⟨-1, -1, 0⟩]

/-- The cycle has one copy of each sign point. -/
@[expose] def cycleCopies : Fin 8 → Point :=
  ![⟨1, 1, 1⟩, ⟨1, 1, -1⟩, ⟨1, -1, 1⟩, ⟨1, -1, -1⟩,
    ⟨-1, 1, 1⟩, ⟨-1, 1, -1⟩, ⟨-1, -1, 1⟩, ⟨-1, -1, -1⟩]

/-- The positive-skew source has A,B,C,D,D,E,E,F, retaining both D and both E labels. -/
@[expose] def sourceCopies : Fin 8 → Point :=
  ![⟨1, 1, 1⟩, ⟨1, 1, -1⟩, ⟨1, -1, 1⟩, ⟨1, -1, -1⟩,
    ⟨1, -1, -1⟩, ⟨-1, 1, -1⟩, ⟨-1, 1, -1⟩, ⟨-1, -1, 1⟩]

/-- Cyclic abstract point cloud on the labelled eleven-ticket alphabet. -/
@[expose] def cycleCloud : Ticket → Point := Sum.elim cyclicRim cycleCopies

/-- Transitive abstract point cloud on the labelled eleven-ticket alphabet. -/
@[expose] def sourceCloud : Ticket → Point := Sum.elim sourceRim sourceCopies

theorem copies_inside : (∀ i, Cube (cycleCopies i)) ∧ (∀ i, Cube (sourceCopies i)) := by
  decide

theorem abstract_cycle {e : Point} (he : Cube e) : mass Finset.univ cycleCopies e = 1 := by
  cases e with
  | mk x y z =>
    change (x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1) ∧ (z = 1 ∨ z = -1) at he
    rcases he with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide

theorem abstract_source {e : Point} (he : Cube e) :
    8 * (mass Finset.univ sourceCopies e : ℤ) =
    8 + 2 * e.first - 2 * e.third - 2 * e.first * e.second - 2 * e.second * e.third +
      e.first * e.second * e.third * 4 := by
  cases e with
  | mk x y z =>
    change (x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1) ∧ (z = 1 ∨ z = -1) at he
    rcases he with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
