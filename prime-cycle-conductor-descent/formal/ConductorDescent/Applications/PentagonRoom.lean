module

public import ConductorDescent.Applications.PentagonSheet
public import ConductorDescent.Applications.PentagonCarry

/-!
# Testing the children against their parent

Each first-child count must fit in its parent cell. Form the
second half by subtraction and compare the two packed halves to
fix the common orientation.
-/

public section

namespace ConductorDescent.Pentagon.Check

open Binary Grid OddCatalog Nineteen.SignedKeys


namespace Sheet

variable (b : Sheet) (s : Stage)

/-- Count in a cell of the first half. -/
@[expose]
def lower (j : ℕ) := slice b.raw (j*3)

/-- Combined count inherited from a parent. -/
@[expose]
def together (j : ℕ) := b.fetch s (fun r => cell r j)

/-- Each requested count fits in its parent. -/
@[expose]
def room :=
  requireAll (fun j => flip (gt (b.lower j) (b.together s j) 3)) s.cells

/-- Remaining count at one cell. -/
@[expose]
def upper (j : ℕ) := subtract 3 (b.together s j) (b.lower j)

/-- All second halves as packed binary words. -/
@[expose]
def rest := fields 3 (b.upper s)

/-- First half no greater than the second. -/
@[expose]
def oriented := flip (gt b.raw (b.rest s) s.span)

variable {b : Sheet} {s : Stage} {i j : ℕ}

/-- The parent lookup and containment tests have passed. -/
structure Fits (b : Sheet) (s : Stage) (i : ℕ) : Prop where
  small : i < width
  listed : (b.found s).testBit i = true
  room : (b.room s).testBit i = true

theorem read_lower (b : Sheet) (i : ℕ) (hj : j < s.cells) :
    value (b.lower j) 3 i = cell (b.code s i) j := by
  have ht : j*3+3 ≤ s.length := by rw [Stage.length, Stage.span]; omega
  exact read_slice _ ht

theorem read_together (hi : i < width) (hh : (b.found s).testBit i = true) (j : ℕ) :
    value (b.together s j) 3 i = cell (s.source (b.code s i)) j :=
  read_fetch hi hh (fun r => cell r j) (piece_lt _ _ _)

theorem Fits.within (h : Fits b s i) (hj : j < s.cells) :
    cell (b.code s i) j ≤ cell (s.source (b.code s i)) j := by
  have he := (require_bit h.small _ _).mp h.room j hj
  rwa [le_bit h.small, read_lower _ _ hj, read_together h.small h.listed] at he

theorem Fits.read_upper (h : Fits b s i) (hj : j < s.cells) :
    value (b.upper s j) 3 i = s.rest (b.code s i) j := by
  rw [upper, read_subtract h.small, read_lower _ _ hj, read_together h.small h.listed,
    ite_eq_left (h.within hj), Stage.rest]

theorem Fits.read_rest (h : Fits b s i) : value (b.rest s) s.span i = s.other (b.code s i) := by
  rw [rest, Stage.span, read_fields (by decide), Stage.other]
  exact pack_congr fun _ hj => h.read_upper hj

theorem read_layout (b : Sheet) (s : Stage) (i : ℕ) :
    value b.raw s.span i = piece (b.code s i) 0 s.span := by
  have he : 0+s.span ≤ s.length := by rw [Stage.length]; omega
  rw [code, ← read_slice _ he, show slice b.raw 0 = b.raw from by funext j; simp [slice]]

theorem Fits.order (h : Fits b s i) (ho : (b.oriented s).testBit i = true) :
    piece (b.code s i) 0 s.span ≤ s.other (b.code s i) := by
  rwa [oriented, le_bit h.small, read_layout, h.read_rest] at ho

end Sheet

end ConductorDescent.Pentagon.Check
