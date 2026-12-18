module

public import ConductorDescent.Applications.PlaneSigns
public import ConductorDescent.Applications.DifferenceTests

/-!
# Finite check of four signed classes

The first mask selects pairs of five-slot lists. The second
selects signed histograms for such a pair. Only the surviving
assignments are tested against the exact integer energy identity.
-/

public section

namespace ConductorDescent.Plane

open DifferenceTests

/-- Sum over the positions numbered below n. -/
@[expose]
def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => addUp f n + f n

/-- Five slots per row, with digit one present in at least one row. -/
@[expose]
def valid (t : ℕ) : Bool :=
  number t 0 1 + number t 1 1 != 0 &&
    addUp (number t 0) 9 == 5 && addUp (number t 1) 9 == 5

/-- Read a sign assignment at an ordinary position. -/
@[expose]
def readSign (t s r i : ℕ) : ℕ :=
  if i = 0 then 0 else signValue t r i (digit s (column i))

/-- Read the forced sign at the marked position as well. -/
@[expose]
def readAll (t s r i : ℕ) : ℕ :=
  if i = 0 then (5 - addUp (readSign t s r) 9 % 5) % 5 else readSign t s r i

/-- Local table of weights for zero, one or two slots. -/
@[expose]
def charge (i n a : ℕ) : ℕ :=
  if n = 0 then 0 else
    let small := a = 1 ∨ a = 4
    if i = 0 then if a = 0 then 20 else if small then 4 else 16
    else if n = 1 then if a = 0 then 0 else if small then 24 else 16
    else if a = 0 then 0 else if small then 64 else 96

/-- Energy on one row. -/
@[expose]
def score (t s r : ℕ) : ℕ :=
  addUp (fun i => charge i (number t r i) (readAll t s r i)) 9

/-- Check the energy for every surviving sign assignment. -/
@[expose]
def checkSigns (x : ℕ → ℕ) (t : ℕ) : Bool :=
  scan (fun s => score t s 0 + score t s 1 != 200) 0 (correlations x t 12) 14

/-- Check all slot allocations for these four classes. -/
@[expose]
def checkClasses (a b c : ℕ) : Bool :=
  let x := residue a b c
  scan (fun t => !valid t || checkSigns x t) 0 (candidates x) 14

/-- Lexicographic code, largest label first. -/
@[expose]
def key (a b c : ℕ) : ℕ := 169 * c + 13 * b + a

/-- A portion of the sorted triples in the positive half. -/
@[expose]
def interval (lo hi : ℕ) : Bool :=
  below (fun c => below (fun b => below (fun a =>
    decide (a ≤ 1 ∨ key a b c < lo ∨ hi ≤ key a b c) || checkClasses a b c) b) c) 13

end ConductorDescent.Plane
