module

public import ConductorDescent.Interval.SevenSites.Word

/-!
# A test on individual rows

Each admissible row has a score. A small lookup table must give
the same entry to opposite scores. A row with two different
nonzero digits requires entry 40 or 41 according to the sign
of its score. The other rows require entries below 40.
-/

public section

namespace ConductorDescent.Interval.SevenSites

/-- Number of sites carrying a nonzero digit. -/
@[expose] def mass (u : Word) : ℕ := seven fun i => if u i = 0 then 0 else 1

/-- Bit offset of the six-bit label shared by opposite scores. -/
@[expose] def slot (x : ℤ) : ℕ := 6 * (x.natAbs % 73939)

/-- First nonzero digit in site order, or zero for the zero word. -/
@[expose] def first (u : Word) : Digit :=
  if u 0 ≠ 0 then u 0 else if u 1 ≠ 0 then u 1 else
  if u 2 ≠ 0 then u 2 else if u 3 ≠ 0 then u 3 else
  if u 4 ≠ 0 then u 4 else if u 5 ≠ 0 then u 5 else u 6

/-- Every nonzero digit of the word equals r. -/
@[expose] def Flat (u : Word) (r : Digit) : Prop := ∀ i, u i = 0 ∨ u i = r

instance (u : Word) (r : Digit) : Decidable (Flat u r) := by unfold Flat; infer_instance

/-- Encode the mass and squared digit for a flat word, or the score sign otherwise. -/
@[expose] def mark (u : Word) : ℕ :=
  let r := first u
  if Flat u r then mass u + 8 * (r*r).val
  else if score base u < 0 then 40 else 41

/-- At zero stock the table must give the mark, and a zero score must imply flatness. -/
@[expose] def Valid (b : ℕ) (u : Word) : Prop :=
  stock base u = 0 → (b >>> slot (score base u)) % 64 = mark u ∧
    (score base u = 0 → Flat u (first u))

instance (b : ℕ) (u : Word) : Decidable (Valid b u) := by unfold Valid; infer_instance

end ConductorDescent.Interval.SevenSites
