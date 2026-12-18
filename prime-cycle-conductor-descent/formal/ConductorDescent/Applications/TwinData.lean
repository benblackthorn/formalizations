module

public import ConductorDescent.Applications.TwinProposal
public import ConductorDescent.Applications.TwinSystem

/-!
# Checking one block of proposed records

There are two ways to exclude a sign vector. The last
coordinate can be a pivot. Otherwise the check bounds the
number of free coordinates by two and reconstructs all
possible sign solutions.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

/-- A membership column of the proposed ten-sets. -/
@[expose]
def start (j : ℕ) : ℕ := OddCatalog.small
  (fun i => ColumnBank.column table.1 i &&& DigitCheck.mask 24739) j

/-- A membership column of the three sets describing a record. -/
@[expose]
def field (j : ℕ) : ℕ := ColumnBank.column table.2 j &&& DigitCheck.mask 59803

/-- A window in one set of columns, beginning at the indicated record. -/
@[expose]
def cut (a w c j : ℕ) : ℕ := OddCatalog.small
  (fun i => (field (29 * c + i) >>> a) &&& DigitCheck.mask w) j

/-- Recovered values at the four assignments of two signs. -/
@[expose]
def recover (w : ℕ) (M : ℕ → Lanes) (i : ℕ) : Lanes :=
  total (fun j =>
    times (broadcast w 4 (get w j (basis w 11 14 2 M i))) (Refinement.signs w 2 j)) 2

/-- All assignments giving some entry outside the two signs. -/
@[expose]
def bad (w : ℕ) (M : ℕ → Lanes) : ℕ :=
  let v := recover w M
  Plane.anyBit (fun i => ((v i).nz ^^^ DigitCheck.mask (w * 4)) ||| (v i).two) 11

/-- Exclusion of every sign solution with extra coordinate one. -/
@[expose]
def solved (w : ℕ) (M : ℕ → Lanes) : Bool :=
  let P := pivot w 11 14 M
  let r := hit w P 10
  let a := tally w P 11 1 ||| tally w P 11 2
  (r ||| a == DigitCheck.mask w) &&
    (bad w M ||| repeatBits w 4 r == DigitCheck.mask (w * 4))

/-- All records in the window have k simple sites and pass the test. -/
@[expose]
def passes (a w k : ℕ) : Bool :=
  let m := cut a w
  decide (k < 30) &&
    ((OddCatalog.walk 30 (m 1) (fun _ => 1) 29 k &&& DigitCheck.mask w) == DigitCheck.mask w) &&
    solved (w * Solo.weightCard k (k / 2)) (traceRow w k (m 0) (m 1) (m 2))

/-- Each index of this interval is covered by a successful check. -/
@[expose]
def Clear (a l : ℕ) : Prop :=
  ∀ i, a ≤ i → i < a + l → ∃ b w k, b ≤ i ∧ i < b + w ∧ w ≤ OddCatalog.width ∧
    passes b w k = true

variable {a l w k : ℕ}

theorem window (h : passes a w k = true) (hw : w ≤ OddCatalog.width) : Clear a w :=
  fun _ hi hi' => ⟨a, w, k, hi, hi', hw, h⟩

theorem Clear.append (h : Clear a l) (g : Clear (a + l) w) : Clear a (l + w) := by
  intro i hi hi'
  rcases lt_or_ge i (a + l) with he | he
  · exact h i hi he
  exact g i he (by omega)

end ConductorDescent.Twin
