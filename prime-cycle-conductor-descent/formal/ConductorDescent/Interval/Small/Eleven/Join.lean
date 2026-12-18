module

public import ConductorDescent.Interval.Small.Eleven.GridCheck

/-!
# A two-entry lookup and three-entry traversal
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {D : ℕ}


/-- Lookup of ordered entry pairs by the sum of their line values. -/
abbrev Pairs := ℤ → List (ℕ × ℕ)

/-- Correlation at the indicated shifts, with index D contributing zero. -/
@[expose]
def value (D : ℕ) (R : Data) (s b x : ℕ) : ℤ :=
  if x = D then 0 else R (s%11) ((x*b)%D)

/-- Entry contribution at zero time shift and exponent multiplier one. -/
@[expose]
def lineValue (D : ℕ) (R : Data) (x : ℕ) := value D R 0 1 x

/-- Check that each ordered pair appears under its sum in the lookup table. -/
@[expose]
def pairCheck (D : ℕ) (R : Data) (P : Pairs) : Bool :=
  (List.range (D+1)).all fun x => (List.range (D+1)).all fun y =>
    (P (lineValue D R x + lineValue D R y)).contains (x,y)

/-- Check whether the multipliers a and b give a negative value in the positivity test. -/
@[expose]
def violation (D : ℕ) (R : Data) (x y z u v a b : ℕ) : Bool :=
  decide (24 * R 0 0 + 22 * (value D R a b x + value D R (a*2) b y +
    value D R (a*3) b z + value D R (a*4) b u + value D R (a*5) b v) < 0)

/-- Candidate time and exponent multipliers for testing a word. -/
abbrev Trials (D : ℕ) := List (Fin 11 × Fin D)

/-- Accept the zero wave or find a trial that contradicts positivity for these five entries. -/
@[expose]
def testFive (D : ℕ) (R : Data) (T : Trials D) (x y z u v : ℕ) : Bool :=
  (x == D && y == D && z == D && u == D && v == D) ||
    T.any fun p => violation D R x y z u v p.1 p.2

/-- Fix the third entry, scan the last two and look up all balancing first pairs. -/
@[expose]
def scan (D : ℕ) (R : Data) (P : Pairs) (T : Trials D) (z : ℕ) : Bool :=
  (List.range (D+1)).all fun u => (List.range (D+1)).all fun v =>
    let key := -(lineValue D R z + lineValue D R u + lineValue D R v)
    (P key).all fun p => testFive D R T p.1 p.2 z u v

/-- Encode a missing exponent by D and each present exponent by its least residue. -/
@[expose]
def index (D : ℕ) : Option (Fin D) → ℕ
  | none => D
  | some i => i.val

theorem mem (o : Option (Fin D)) : index D o ∈ List.range (D+1) := by
  cases o <;> simp [index]

theorem at_end (o : Option (Fin D)) : index D o = D ↔ o = none := by
  cases o with
  | none => simp [index]
  | some i => simp [index,i.isLt.ne]

end ConductorDescent.Interval.Small.ElevenSites
