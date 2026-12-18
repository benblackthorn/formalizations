module

public import ConductorDescent.Interval.NineChart
public import ConductorDescent.Interval.PrismForms

/-!
# Coordinates of a lift

A spot fixes the row, the low time digit, the grade
and the colour. A single letter in that spot determines
both high digit moments from the first. A repeated
letter leaves the second moment as a separate variable.
-/

public section

namespace ConductorDescent.Interval.Lift

universe u v

open Nine Finset

/-- A position in one of the two low digit tables. -/
structure Spot where
  /-- False for the first row and true for the second. -/
  side : Bool
  /-- Time on the quotient of order three. -/
  time : Fin 3
  /-- True for grade one and false for grade zero. -/
  upper : Bool
  /-- Colour of the letter within its grade. -/
  colour : Fin 7
  deriving DecidableEq, Fintype

/-- The indicated grade, written as a residue. -/
@[expose]
def level (p : Bool) : Fin 7 := if p then 1 else 0

/-- The low digit count before splitting the high digit. -/
@[expose]
def count (t : Prism.Table) (s : Spot) : ℕ :=
  let r := if s.side then t.2 else t.1
  Prism.pop (if s.upper then r.2 else r.1) s.time s.colour

/-- The carry uses `none`. A spot has first and second moment slots. -/
abbrev Key := Option (Bool × Spot)

/-- The active variables, including all second moments at repeated spots. -/
@[expose]
def active (n : Spot → ℕ) : Key → Bool
  | none => true
  | some (b,s) => decide (b.toNat < n s)

/-- Inactive variables have value zero. -/
@[expose]
def restrict (n : Spot → ℕ) (v : Key → F) (k : Key) : F := if active n k then v k else 0

/-- First moment. -/
@[expose]
def X (n : Spot → ℕ) (v : Key → F) (s : Spot) : F :=
  restrict n v (some (false,s))

/-- Second moment, with the forced square in a singleton spot. -/
@[expose]
def Y (n : Spot → ℕ) (v : Key → F) (s : Spot) : F :=
  if n s = 1 then X n v s ^ 2 else restrict n v (some (true,s))

/-- A whole low time fibre (row, time) or a directed difference
(time, grade, colour). -/
abbrev Query := (Bool × Fin 3) ⊕ (Fin 3 × Bool × Fin 7)

/-- The target of a directed difference, used when the grade is large enough. -/
@[expose]
def target (s : Spot) (r : Fin 3) (up : Bool) (c : Fin 7) : Spot :=
  ⟨s.side,s.time-r,s.upper && !up,s.colour-c⟩

/-- All low positions in row and time order. -/
@[expose]
def spots : List Spot :=
  [false,true].flatMap fun b => (List.finRange 3).flatMap fun x =>
    [false,true].flatMap fun p => (List.finRange 7).map fun c => ⟨b,x,p,c⟩

theorem spots_sum (f : Spot → F) :
    (spots.map f).sum = ∑ b, ∑ x, ∑ p, ∑ c, f ⟨b,x,p,c⟩ := by
  have expand {I : Type} (l : List I) (g : I → List F) :
      (l.flatMap g).sum = (l.map fun i => (g i).sum).sum := by
    induction l <;> simp_all
  have range {k : ℕ} (g : Fin k → F) : ((List.finRange k).map g).sum = ∑ i, g i := by
    rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  simp only [spots,List.map_flatMap,List.map_map,Function.comp_def,expand,range,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Fintype.sum_bool]
  rw [add_comm]
  congr 1 <;> apply sum_congr rfl <;> intros <;> rw [add_comm]

end ConductorDescent.Interval.Lift
