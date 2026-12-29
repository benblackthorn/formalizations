module

public import BHFifthSections
public import BHP12ModelTests

/-! Certificates for the 25 modes above block zero at a fixed height.
Following a rotation edge decreases the rank until its cycle leader.
Only at a leader can a mixed word be needed to continue to the joint root. -/

public section

namespace Butson.Fifth.Orbit

open DirectionLaw DirectionLaw.Optimizer
open DirectionLaw.Exceptional.PowerTrace
open BHT11FifthGap (Base)
local notation "Z" => ZMod 5

noncomputable section

/-- A rotation edge, its leader and rank, and an optional mixed shortcut. -/
structure Cell where
  /-- The end of five ordinary steps. -/
  target : Base
  /-- Distinguished point on this rotation cycle. -/
  leader : Base
  /-- Descent measure along the prescribed path. -/
  depth : ℕ
  /-- Index of the additional twist word for a nonterminal leader. -/
  twist : ℕ
  /-- Endpoint of that twist word. -/
  landing : Base

/-- Every pair of coordinates has one certificate entry. -/
abbrev Table := Base → Cell

/-- A rotation edge with no extra twist specified. -/
@[expose] def edge (y r : Base) (n : ℕ) : Cell := ⟨y,r,n,0,y⟩

/-- A row of the table, including its fixed zero frequency. -/
@[expose] def row (i : Z) (a b c d : Cell) : Z → Cell :=
  list5 (edge (i,0) (i,0) 0) a b c d

/-- The five rows are ordered by the first coordinate. -/
@[expose] def table (a b c d e : Z → Cell) : Table :=
  fun x => list5 a b c d e x.1 x.2

/-- Unit with inverse two. -/
@[expose] def three : Zˣ := ⟨3,2,by decide,by decide⟩

/-- Unit with inverse three. -/
@[expose] def two : Zˣ := ⟨2,3,by decide,by decide⟩

/-- Three short words returning the block coordinate to zero. -/
@[expose] def bridge (π : Family 5) (k : ℕ) (z : Address) : Address :=
  if k = 0 then turn π (turn π (act π three (turn π z)))
  else if k = 1 then turn π (act π three (turn π (turn π z)))
  else turn π (act π two (turn π z))

/-- A rotation successor and a descending step to a joint root. -/
@[expose] def Valid (π : Family 5) (h : Z) (s : Table) : Prop :=
  ∀ t d : Z, let x := (t,d)
    (turn π)^[5] (atZero h x) = atZero h (s x).target ∧
    (s (s x).target).leader = (s x).leader ∧
    (x ≠ (s x).leader → (s (s x).target).depth < (s x).depth) ∧
    (x = (s x).leader → d = 0 ∨ x = (0,1) ∨
      (bridge π (s x).twist (atZero h x) = atZero h (s x).landing ∧
        (s (s x).landing).depth < (s x).depth))

/-- The certificate is checked using only equality and order on finite coordinates. -/
instance check (π : Family 5) (h : Z) (s : Table) : Decidable (Valid π h s) := by
  unfold Valid
  infer_instance

/-- The leaders, as an explicit finite subset of a single section. -/
@[expose] def leaders (s : Table) : Finset Base :=
  Finset.univ.filter fun x => x = (s x).leader

end

end Butson.Fifth.Orbit
