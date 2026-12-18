module

public import ConductorDescent.Census24.Menus
public import ConductorDescent.Census24.Runs

/-!
# Labels for tied keys

A label is the combined address plus 65536 times its color.
Colors zero and one are reserved for unmatched rows on the left
and right. Every other color names a proposed rectangle of matches,
the Cartesian product of two lists of addresses.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Group → Rectangle

/-- The low field of a label. -/
@[expose]
def index (x : ℕ) : ℕ := Nat.mod x 65536

/-- Its remaining field. -/
@[expose]
def color (x : ℕ) : ℕ := Nat.div x 65536

/-- The index in the right list starts at zero. -/
@[expose]
def joined (r : ℕ) (m n : Menu) (i : ℕ) : ℕ :=
  if Nat.blt i m.size then m.key i else opposite r (n.key (Nat.sub i m.size))

/-- Each reserved color belongs to only one side. -/
@[expose]
def listed (g : List Rectangle) (side i c : ℕ) : Bool :=
  Nat.beq c side || (Nat.ble 2 c &&
    let p := g.getD (Nat.sub c 2) ([],[])
    if Nat.beq side 0 then p.1.contains i else p.2.contains i)

/-- Test one label. -/
@[expose]
def permitted (m n : Menu) (g : List Rectangle) (x : ℕ) : Bool :=
  let i := index x
  Nat.blt i (Nat.add m.size n.size) &&
    if Nat.blt i m.size then listed g 0 i (color x)
    else listed g 1 (Nat.sub i m.size) (color x)

/-- Require increasing keys, or a common color and increasing indices on a tie. -/
@[expose]
def rises (f : ℕ → ℕ) (x y : ℕ) : Bool :=
  let i := index x
  let j := index y
  Nat.blt (f i) (f j) ||
    (Nat.beq (f i) (f j) && Nat.beq (color x) (color y) && Nat.blt i j)

/-- The rule for the two menus and the proposed matches. -/
@[expose]
def rule (r : ℕ) (m n : Menu) (g : List Rectangle) : Rule :=
  ⟨permitted m n g, rises (joined r m n)⟩

/-- The comparison expressed independently of Boolean operations. -/
@[expose]
def Precedes (f : ℕ → ℕ) (x y : ℕ) : Prop :=
  f (index x) < f (index y) ∨
    (f (index x) = f (index y) ∧ color x = color y ∧ index x < index y)

variable {f : ℕ → ℕ} {x y z : ℕ}

theorem rises_iff : rises f x y = true ↔ Precedes f x y := by
  simp only [rises, Precedes, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq,
    Nat.beq_eq, and_assoc]

instance transPrecedes (f : ℕ → ℕ) : Trans (Precedes f) (Precedes f) (Precedes f) where
  trans := by
    intro x y z h k
    unfold Precedes at *
    omega

theorem Precedes.ne (h : Precedes f x y) : index x ≠ index y := by
  intro he
  rcases h with h | ⟨_,_,h⟩
  · rw [he] at h
    exact Nat.lt_irrefl _ h
  exact h.ne he

theorem Precedes.tie (h : Precedes f x y) (he : f (index x) = f (index y)) :
    color x = color y := (h.resolve_left (by omega)).2.1

end ConductorDescent.Census24
