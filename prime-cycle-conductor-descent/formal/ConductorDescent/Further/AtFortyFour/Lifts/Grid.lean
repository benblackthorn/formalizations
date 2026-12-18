module

public import ConductorDescent.Further.AtFortyFour.Lifts.Change

/-!
# Extending a list of possible prefixes

A row of the grid specifies a partial assignment. A new ternary variable
gives three copies of each row, labelled zero, one and two. For a binary
variable only the first two copies are needed.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

open Pack

/-- A table of partial assignments, with the values of each coordinate packed into a column. -/
structure Grid where
  /-- Number of partial assignments in the table. -/
  width : ℕ
  /-- Number of assigned coordinates in each row, including the constant. -/
  count : ℕ
  /-- Packed values of each coordinate across all partial assignments. -/
  col : ℕ → Pack

namespace Grid

/-- Row `i` exists and agrees with `v` on every assigned coordinate. -/
@[expose]
def holds (g : Grid) (v : ℕ → ZMod 3) (i : ℕ) : Prop :=
  i < g.width ∧ ∀ j < g.count, (g.col j).read i = v j

/-- The single initial assignment, with only the constant one specified. -/
@[expose]
def start : Grid := ⟨1,1,fun _ => point 0⟩

theorem initial {v : ℕ → ZMod 3} (h : v 0 = 1) : start.holds v 0 := by
  constructor
  · decide
  intro j hj
  have e : j = 0 := by change j < 1 at hj; omega
  subst j
  rw [h]
  rfl

/-- A column with ones at the first `w` positions and zeros above them. -/
@[expose]
def full (w : ℕ) : Pack := ⟨2^w-1,0⟩

theorem full_read {w i : ℕ} (hi : i < w) : (full w).read i = 1 := by
  simp [Pack.read, full, bit, hi, Nat.testBit_two_pow_sub_one]

/-- Make `n` copies of each row, assigning the copy index modulo three to a new coordinate. -/
@[expose]
def grow (g : Grid) (n : ℕ) : Grid :=
  ⟨g.width*n,g.count+1,fun j =>
    if j = g.count then concat g.width n (fun a => scale a (full g.width))
    else concat g.width n (fun _ => g.col j)⟩

theorem grow_holds {g : Grid} {v : ℕ → ZMod 3} {i n : ℕ} (h : g.holds v i)
    (le : (v g.count).val < n) : ∃ j, (g.grow n).holds v j := by
  let a := (v g.count).val
  have ha : a < n := le
  refine ⟨g.width*a+i, ?_, ?_⟩
  · have x := Nat.mul_le_mul_left g.width ha
    rw [Nat.mul_succ] at x
    exact (Nat.add_lt_add_left h.1 _).trans_le x
  intro j hj
  change j < g.count+1 at hj
  simp only [grow]
  split
  · next e =>
    rw [read_concat _ ha h.1, read_scale, full_read h.1, mul_one, e]
    exact ZMod.natCast_zmod_val _
  next e =>
    rw [read_concat _ ha h.1]
    exact h.2 _ (by omega)

/-- Extend by the given number of variables, allowing all three values at each step. -/
@[expose]
def extend (g : Grid) : ℕ → Grid
  | 0 => g
  | n+1 => (extend g n).grow 3

theorem extend_holds {g : Grid} {v : ℕ → ZMod 3} {i : ℕ} (h : g.holds v i) (n : ℕ) :
    ∃ j, (g.extend n).holds v j := by
  induction n with
  | zero => exact ⟨i,h⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih
    exact grow_holds hj (ZMod.val_lt _)

end Grid
end Lift

end ConductorDescent.FortyFour
