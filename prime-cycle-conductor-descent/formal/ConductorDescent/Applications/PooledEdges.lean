module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.PooledTable
public import ConductorDescent.Applications.PlaneSieve

/-!
# Simultaneous tests on the two completed rows

The labels are exponents from zero to twenty-four. Edges run from
their second endpoint to their first. Compare the first three
multiplicities of a directed difference with the multiplicities
from single slots at both endpoints.
-/

public section

namespace ConductorDescent.Pooled

open Plane (unionList)
open Packed renaming Triple → Edge

/-- The complete signed list, including the common mark. -/
@[expose]
def signed (x : List ℕ) : List ℕ := 0 :: (x ++ x.map (25 - ·))

/-- Location of a label in a specified row. -/
@[expose]
def addr (x : List ℕ) (r i : ℕ) : ℕ :=
  if i = 0 then 4 * x.length + r
  else 4 * x.idxOf (min i (25 - i)) + 2 * r + if i ≤ 12 then 0 else 1

/-- One or more slots. -/
@[expose]
def present (x : List ℕ) (r i : ℕ) : ℕ := (lookup x.length (addr x r i)).2.1

/-- Exactly one slot. -/
@[expose]
def once (x : List ℕ) (r i : ℕ) : ℕ := (lookup x.length (addr x r i)).2.2

/-- All valid allocations for this many columns. -/
@[expose]
def all (x : List ℕ) : ℕ := 2 ^ (lookup x.length 0).1 - 1

/-- Edges of given difference, encoded by row, first digit and second digit. -/
@[expose]
def edges (x : List ℕ) (d : ℕ) : List Edge :=
  (signed x).flatMap fun i =>
    let j := (i + d) % 25
    if (signed x).contains j then [(0, j, i), (1, j, i)] else []

/-- The two labels occur in this row. -/
@[expose]
def active (x : List ℕ) (e : Edge) : ℕ :=
  present x e.1 e.2.1 &&& present x e.1 e.2.2

/-- Both endpoints occur and at least one occupies more than one slot. -/
@[expose]
def multiple (x : List ℕ) (e : Edge) : ℕ :=
  omitBits (active x e) (once x e.1 e.2.1 &&& once x e.1 e.2.2)

/-- At least one, two and three active edges in the list. -/
@[expose]
def counts (x : List ℕ) : List Edge → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | e :: L =>
    let q := active x e
    let c := counts x L
    (c.1 ||| q, c.2.1 ||| (q &&& c.1), c.2.2 ||| (q &&& c.2.1))

/-- Consecutive edges whose outer blocks cannot have equal size. -/
@[expose]
def mismatch (x : List ℕ) (e f : Edge) : ℕ :=
  if e.1 = f.1 ∧ e.2.2 = f.2.1 then
    let c := active x e &&& active x f
    if (e.2.1 == 0) == (f.2.2 == 0) then
      c &&& (once x e.1 e.2.1 ^^^ once x f.1 f.2.2)
    else c
  else 0

/-- A rejected difference bin. -/
@[expose]
def bad (x : List ℕ) (L : List Edge) : ℕ :=
  let c := counts x L
  let thin := omitBits c.2.1 (unionList (multiple x) L)
  let chains := unionList (fun e => unionList (mismatch x e) L) L
  omitBits c.1 c.2.1 ||| omitBits (thin ||| chains) c.2.2

/-- Endpoint order after centering. -/
@[expose]
def rising (d : ℕ) (e : Edge) : Bool :=
  (d * e.2.1 + 12) % 25 < (d * e.2.2 + 12) % 25

/-- Opposite orders in one bin preclude this particular centered lift. -/
@[expose]
def clash (x : List ℕ) (d : ℕ) (L : List Edge) : ℕ :=
  unionList (fun e => if rising d e then active x e else 0) L &&&
    unionList (fun e => if rising d e then 0 else active x e) L

/-- All the indicated centered lifts fail. -/
@[expose]
def failures (x : List ℕ) (B : List (List Edge)) : ℕ → ℕ
  | 0 => all x
  | d + 1 => failures x B d &&& unionList (clash x (d + 1)) B

/-- Surviving allocations with no centered lift. -/
@[expose]
def candidates (x : List ℕ) : ℕ :=
  let B := (List.range 12).map fun i => edges x (i + 1)
  omitBits (failures x B 12) (unionList (bad x) B)

end ConductorDescent.Pooled
