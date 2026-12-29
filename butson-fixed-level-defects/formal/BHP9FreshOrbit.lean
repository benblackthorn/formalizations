module

public import BHP9FreshData
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Prod

public section

namespace BHP9.Fresh.Orbit

/-- Twelve simultaneous site permutations preserving crossed rectangle exponents. -/
abbrev Move := Fin 12

/-- Read one of six entries by its site index. -/
@[expose] def s6 {α : Type} (a b c d e f : α) (i : Site) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

/-- Evaluate a six-by-six table at a seed cell. -/
@[expose] def tab6 {α : Type} (a b c d e f : Site → α) (p : Cell) : α :=
  s6 a b c d e f p.1 p.2

/-- Site permutation assigned to a selected symmetry of the seed. -/
@[expose] def act (t : Move) : Site → Site :=
  match t.val with
  | 0 => s6 0 1 2 3 4 5
  | 1 => s6 1 0 3 2 4 5
  | 2 => s6 1 0 2 3 5 4
  | 3 => s6 0 1 3 2 5 4
  | 4 => s6 2 3 4 5 0 1
  | 5 => s6 3 2 5 4 0 1
  | 6 => s6 3 2 4 5 1 0
  | 7 => s6 2 3 5 4 1 0
  | 8 => s6 4 5 0 1 2 3
  | 9 => s6 5 4 1 0 2 3
  | 10 => s6 5 4 0 1 3 2
  | _ => s6 4 5 1 0 3 2

/-- Inverse site permutation undoing the selected symmetry. -/
def undo (t : Move) : Site → Site :=
  match t.val with
  | 0 => s6 0 1 2 3 4 5
  | 1 => s6 1 0 3 2 4 5
  | 2 => s6 1 0 2 3 5 4
  | 3 => s6 0 1 3 2 5 4
  | 4 => s6 4 5 0 1 2 3
  | 5 => s6 4 5 1 0 3 2
  | 6 => s6 5 4 1 0 2 3
  | 7 => s6 5 4 0 1 3 2
  | 8 => s6 2 3 4 5 0 1
  | 9 => s6 3 2 4 5 1 0
  | 10 => s6 2 3 5 4 1 0
  | _ => s6 3 2 5 4 0 1

/-- Row phase exponents for the signed action of a seed symmetry. -/
def row (t : Move) : Site → ℕ :=
  match t.val with
  | 0 => s6 0 0 0 0 0 0
  | 1 => s6 0 0 6 6 6 6
  | 2 => s6 0 0 0 0 6 6
  | 3 => s6 0 0 6 6 0 0
  | 4 => s6 0 0 8 8 0 0
  | 5 => s6 0 0 2 2 6 6
  | 6 => s6 0 0 8 8 6 6
  | 7 => s6 0 0 2 2 0 0
  | 8 => s6 0 0 0 0 4 4
  | 9 => s6 0 0 6 6 10 10
  | 10 => s6 0 0 0 0 10 10
  | _ => s6 0 0 6 6 4 4

/-- Column phase exponents for the signed action of a seed symmetry. -/
def col (t : Move) : Site → ℕ :=
  match t.val with
  | 0 => s6 0 0 0 0 0 0
  | 1 => s6 0 0 6 6 6 6
  | 2 => s6 0 0 0 0 6 6
  | 3 => s6 0 0 6 6 0 0
  | 4 => s6 0 0 4 4 0 0
  | 5 => s6 0 0 10 10 6 6
  | 6 => s6 0 0 4 4 6 6
  | 7 => s6 0 0 10 10 0 0
  | 8 => s6 0 0 0 0 8 8
  | 9 => s6 0 0 6 6 2 2
  | 10 => s6 0 0 0 0 2 2
  | _ => s6 0 0 6 6 8 8

/-- Site permutation with both inverse identities. -/
@[expose] def perm (t : Move) : Site ≃ Site where
  toFun := act t
  invFun := undo t
  left_inv := by
    intro i
    fin_cases t <;> fin_cases i <;> decide
  right_inv := by
    intro i
    fin_cases t <;> fin_cases i <;> decide

/-- Act on both coordinates of a seed cell by the same site permutation. -/
@[expose] def turn (t : Move) : Cell ≃ Cell := Equiv.prodCongr (perm t) (perm t)

/-- Chosen representative of each of the four cell orbits. -/
@[expose] def rep (i : Fin 4) : Cell :=
  match i.val with
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (0,2)
  | _ => (2,0)

/-- Index of the representative for the indicated cell. -/
@[expose] def which : Cell → Fin 4 :=
  tab6
    (s6 0 1 2 2 3 3)
    (s6 1 0 2 2 3 3)
    (s6 3 3 0 1 2 2)
    (s6 3 3 1 0 2 2)
    (s6 2 2 3 3 0 1)
    (s6 2 2 3 3 1 0)

/-- Symmetry carrying a cell to its chosen representative. -/
@[expose] def route : Cell → Move :=
  tab6
    (s6 0 0 0 3 4 7)
    (s6 1 1 2 1 5 6)
    (s6 0 2 8 8 8 10)
    (s6 3 1 9 9 9 11)
    (s6 4 5 8 9 4 4)
    (s6 7 6 10 11 6 6)

theorem covers (p : Cell) : turn (route p) p = rep (which p) := by
  obtain ⟨i,j⟩ := p
  fin_cases i <;> fin_cases j <;> decide

private theorem gauge0 (a b : Site) :
    digit (act 0 a) (act 0 b) % 12 =
      (digit a b + row 0 a + col 0 b) % 12 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem gauge1 (a b : Site) :
    digit (act 1 a) (act 1 b) % 12 =
      (digit a b + row 1 a + col 1 b) % 12 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem gauge2 (a b : Site) :
    digit (act 2 a) (act 2 b) % 12 =
      (digit a b + row 2 a + col 2 b) % 12 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem gauge3 (a b : Site) :
    digit (act 3 a) (act 3 b) % 12 =
      (digit a b + row 3 a + col 3 b) % 12 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem gauge4 (a b : Site) :
    digit (act 4 a) (act 4 b) % 12 =
      (digit a b + row 4 a + col 4 b) % 12 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem gauge5 (a b : Site) :
    digit (act 5 a) (act 5 b) % 12 =
      (digit a b + row 5 a + col 5 b) % 12 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem gauge6 (a b : Site) :
    digit (act 6 a) (act 6 b) % 12 =
      (digit a b + row 6 a + col 6 b) % 12 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem gauge7 (a b : Site) :
    digit (act 7 a) (act 7 b) % 12 =
      (digit a b + row 7 a + col 7 b) % 12 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem gauge8 (a b : Site) :
    digit (act 8 a) (act 8 b) % 12 =
      (digit a b + row 8 a + col 8 b) % 12 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem gauge9 (a b : Site) :
    digit (act 9 a) (act 9 b) % 12 =
      (digit a b + row 9 a + col 9 b) % 12 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem gauge10 (a b : Site) :
    digit (act 10 a) (act 10 b) % 12 =
      (digit a b + row 10 a + col 10 b) % 12 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem gauge11 (a b : Site) :
    digit (act 11 a) (act 11 b) % 12 =
      (digit a b + row 11 a + col 11 b) % 12 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem gauge (t : Move) (a b : Site) :
    digit (act t a) (act t b) % 12 = (digit a b + row t a + col t b) % 12 := by
  fin_cases t
  · exact gauge0 a b
  · exact gauge1 a b
  · exact gauge2 a b
  · exact gauge3 a b
  · exact gauge4 a b
  · exact gauge5 a b
  · exact gauge6 a b
  · exact gauge7 a b
  · exact gauge8 a b
  · exact gauge9 a b
  · exact gauge10 a b
  · exact gauge11 a b

/-- Twelfth-root exponent of the seed entry as a residue modulo twelve. -/
@[expose] def entry (a b : Site) : ZMod 12 := (digit a b : ZMod 12)

private theorem gauge_cast (t : Move) (a b : Site) :
    entry (act t a) (act t b) = entry a b + (row t a : ZMod 12) + (col t b : ZMod 12) := by
  have h := gauge t a b
  rw [← ZMod.val_natCast 12, ← ZMod.val_natCast 12] at h
  simpa only [entry, ZMod.natCast_zmod_val, Nat.cast_add] using
    congrArg (fun x : ℕ => (x : ZMod 12)) h

/-- Alternating sum of the four exponents in the crossed rectangle. -/
@[expose] def code (p q : Cell) : ZMod 12 :=
  entry p.1 q.2 - entry q.1 q.2 + entry q.1 p.2 - entry p.1 p.2

theorem unchanged (t : Move) (p q : Cell) :
    code (turn t p) (turn t q) = code p q := by
  change entry (act t p.1) (act t q.2) - entry (act t q.1) (act t q.2) +
      entry (act t q.1) (act t p.2) - entry (act t p.1) (act t p.2) = code p q
  rw [gauge_cast, gauge_cast, gauge_cast, gauge_cast]
  unfold code
  ring

theorem symmetric (p q : Cell) : code p q = code q p := by
  unfold code
  ring

end BHP9.Fresh.Orbit
