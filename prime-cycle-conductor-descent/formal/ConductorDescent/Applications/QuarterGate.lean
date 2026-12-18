module

public import ConductorDescent.Applications.QuarterValues
public import ConductorDescent.Applications.QuarterCode

/-!
# Checking a proposed quarter record

Invalid choices receive the reserved score. On an accepted
record use the real score or its complement, according to the
side. Every table lookup is indexed by an ordinary number.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels Scalar

/-- Read a single allowed position in the receipt. -/
@[expose]
def holds (ds : Book) (i a b : ℕ) :=
  let z := Positive.address a b
  let word := atIndex (fun j => (row ds i).1.getD j 0) (z/8192)
  decide (a < 462) && decide (b < 462) && word.testBit (z%8192)

/-- Compute the sum of the entries of the two column tables. -/
@[expose]
noncomputable def value (x a b : ℕ) :=
  (atIndex (fun j => Binary.piece (table x 0) (j*48) 48) a +
    atIndex (fun j => Binary.piece (table x 1) (j*48) 48) b) % 2^40

/-- Choose the side of the comparison. -/
@[expose]
noncomputable def orient (g : Group) (i a b : ℕ) :=
  let k := value (host g i) a b
  if i < g.1.length then k else counter target k

/-- Check the mask indices and compute the comparison score. -/
@[expose]
noncomputable def score (g : Group) (ds : Book) (r : ℕ) :=
  let a := first r
  let b := second r
  atIndex (fun i => if holds ds i a b then orient g i a b else limit) (place r)

theorem value_eq (x a b : ℕ) : value x a b = realValue x a b := by
  rw [value, atIndex_eq, atIndex_eq]
  rfl

theorem orient_lt (g : Group) (i a b : ℕ) : orient g i a b < limit := by
  unfold orient
  split <;> exact Nat.mod_lt _ (by decide)

theorem holds_iff (ds : Book) (i a b : ℕ) :
    holds ds i a b = true ↔ a < 462 ∧ b < 462 ∧
      (expand 8192 (row ds i).1).testBit (Positive.address a b) = true := by
  simp only [holds, atIndex_eq, lookup (by decide : 0 < 8192), Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]

theorem score_eq (g : Group) (ds : Book) (r : ℕ) :
    score g ds r = if holds ds (place r) (first r) (second r)
      then orient g (place r) (first r) (second r) else limit := by
  simp only [score, atIndex_eq]

end ConductorDescent.Pentagon.Quarter
