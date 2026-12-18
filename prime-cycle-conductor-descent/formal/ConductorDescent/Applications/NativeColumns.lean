module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.NativeRows
public import ConductorDescent.Applications.OddOrder
public import ConductorDescent.Applications.PlaneBasics

/-!
# Reading a row from three parallel digit planes

Each time position occupies three bits. The high bit encodes digit
four, so it is incompatible with either lower bit. The column tests
act simultaneously on every row in the supplied bank.
-/

public section

namespace ConductorDescent.Nineteen.Columns

open OddCatalog

-- Fifty-seven columns stored as lists of small digits.
export Packed (Bank)

/-- The column carrying one bit from each row. -/
@[expose]
def plane (b : Bank) (j : ℕ) := ColumnBank.column b j

/-- Membership in a digit class at time j. -/
@[expose]
def color (b : Bank) (d j : ℕ) : ℕ := small (fun t => small (fun i =>
  let x := plane b i
  let y := plane b (19+i)
  let z := plane b (38+i)
  if t == 0 then flip (x ||| y ||| z) else if t == 1 then x &&& flip y
  else if t == 2 then y &&& flip x else if t == 3 then x &&& y else z) j) d

/-- All rows with one of the three forbidden bit patterns. -/
@[expose]
def bad (b : Bank) := Plane.anyBit (fun i =>
  plane b (38+i) &&& (plane b i ||| plane b (19+i))) 19

/-- Only the first five binary numerals encode a digit. -/
@[expose]
def Valid (b : Bank) (i : ℕ) : Prop := i < width ∧ (bad b).testBit i = false

/-- Decoder for the three planes at one site. -/
@[expose]
def digit (x y z : Bool) : ZMod 5 :=
  if z then 4 else if y then if x then 3 else 2 else if x then 1 else 0

/-- The row encoded at position i in every column. -/
@[expose]
def row (b : Bank) (i : ℕ) : Word := fun j =>
  digit ((plane b j.val).testBit i) ((plane b (19+j.val)).testBit i)
    ((plane b (38+j.val)).testBit i)

variable {b : Bank} {i j : ℕ}

theorem Valid.bits (h : Valid b i) (hj : j < 19) :
    ((plane b (38+j)).testBit i &&
      ((plane b j).testBit i || (plane b (19+j)).testBit i)) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  have hn : (bad b).testBit i = true :=
    Plane.anyBit_iff.mpr ⟨j, hj, by rw [Nat.testBit_and, Nat.testBit_or]; exact he⟩
  rw [h.2] at hn
  contradiction

private theorem decode : ∀ x y z : Bool, (z && (x || y)) = false → ∀ d : Fin 5,
    ((if d.val == 0 then !(x || y || z) else if d.val == 1 then x && !y
      else if d.val == 2 then y && !x else if d.val == 3 then x && y else z) = true ↔
        digit x y z = (d.val : ZMod 5)) := by decide +kernel

theorem color_bit (h : Valid b i) {d : ℕ} (hd : d < 5) (hj : j < 19) :
    (color b d j).testBit i = true ↔ row b i j = (d : ZMod 5) := by
  have ht := decode _ _ _ (h.bits hj) ⟨d, hd⟩
  simp only [row, ZMod.val_natCast_of_lt hj, color, small_eq, apply_ite (Nat.testBit · i),
    flip_bit h.1, Nat.testBit_or, Nat.testBit_and]
  exact ht

private theorem numeral : ∀ x y z : Bool, (z && (x || y)) = false →
    ∀ k : Fin 3, (digit x y z).val.testBit k.val =
      if k.val = 0 then x else if k.val = 1 then y else z := by decide

theorem plane_bit (h : Valid b i) (hj : j < 57) :
    (plane b j).testBit i = (row b i ↑(j % 19)).val.testBit (j/19) := by
  have hr : j % 19 < 19 := by omega
  have ht := numeral _ _ _ (h.bits hr) ⟨j/19, by omega⟩
  simp only [row, ZMod.val_natCast_of_lt hr]
  dsimp only at ht
  rw [ht]
  split
  · rw [show j % 19 = j by omega]
  split
  · rw [show 19 + j % 19 = j by omega]
  rw [show 38 + j % 19 = j by omega]

end ConductorDescent.Nineteen.Columns
