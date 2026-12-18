module

public import ConductorDescent.SmallNorm.SeptCyclic
public import ConductorDescent.SmallNorm.SeptDihedral
public import ConductorDescent.SmallNorm.SeptLabels
public import ConductorDescent.SmallNorm.SeptRoutes

/-!
# A single traversal for the seventh-root step

The principal comparison uses a least word under changes of
time coordinates and names of classes. The additional check on
single edges keeps the original coordinates. It applies to every
word with four classes whose principal key can be paired.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Either use the sparse list or avoid a specified edge. -/
@[expose]
def permits (s : Verdict) (d : Bool) (m p e : ℕ) : Bool :=
  if e = 0 then allBefore (fun i => compare s d m p (shortRoute i)) (shortCount m)
  else e / 4 < m && e % 4 < e / 4 &&
    allBefore (fun i => carries e (route false i) || compare s d m p (route false i))
      (routeCount m false)

/-- Encode the six unordered edges, larger endpoint first. -/
@[expose]
def edge (i : ℕ) : ℕ :=
  if i = 0 then 4 else if i < 3 then 7 + i else 9 + i

/-- One directed edge with a residue. The first three settings
use the larger endpoint as source. -/
@[expose]
def single (i j : ℕ) : ℕ :=
  let e := edge i
  let a := if j < 3 then e / 4 else e % 4
  let b := if j < 3 then e % 4 else e / 4
  13 ^ 4 - 1 - (12 - (3 * b + j % 3)) * 13 ^ a

/-- Key of a single edge. -/
@[expose]
def value (p i j : ℕ) := cross (gather p (single i j))

/-- Presence of the key in either direction and any phase. -/
@[expose]
def occurs (p v i : ℕ) : Bool :=
  value p i 0 == v || value p i 1 == v || value p i 2 == v ||
    value p i 3 == v || value p i 4 == v || value p i 5 == v

/-- Number of unordered edges producing a key. -/
@[expose]
def copies (p v : ℕ) : ℕ :=
  (occurs p v 0).toNat + (occurs p v 1).toNat + (occurs p v 2).toNat +
    (occurs p v 3).toNat + (occurs p v 4).toNat + (occurs p v 5).toNat

/-- For a given nonzero discrepancy only one side may have two copies. -/
@[expose]
def allowance (s : Verdict) (k v : ℕ) : ℕ :=
  if s.duplicate.read 1 (min k (top - k) + (v <<< 81)) = side k then 2 else 1

/-- The key of the zero discrepancy. -/
@[expose]
def blank : ℕ := 2 * units9 + (2 * units9 <<< 81)

/-- Check the allowance on all six edges and six settings. -/
@[expose]
def singleTest (s : Verdict) (p : ℕ) : Bool :=
  allBefore (fun i => allBefore (fun j =>
    let v := value p i j
    v == blank || copies p v ≤ allowance s (principal (loops p)) v) 6) 6

/-- An earlier encoding lets us skip the principal comparison for this word. -/
@[expose]
def skip (d : Bool) (t : Fin 18) (w h : ℕ) : Bool :=
  h % 20 < actions d && h / 20 < fan t && earlier d w (h % 20) (label t (h / 20)) 10

/-- Select the six tables for the group. -/
@[expose]
def choose (d : Bool) : Verdict := if d then verdictD else verdictC

/-- Test one word with the chosen inventory. -/
@[expose]
def evaluate (d : Bool) (t : Fin 18) (w : ℕ) : Bool :=
  let m := (seed t).groups
  let p := record d w
  let s := choose d
  let u := s.choice.read 12 w
  (m != 4 || role (useFilter d) (principal (loops p)) < 2 || singleTest s p) &&
    (if u < 16 then permits s d m p u else skip d t w (u - 16))

/-- Check the full inventory, starting with the prescribed first symbol. -/
@[expose]
def checkAll (d : Bool) (t : Fin 18) : Bool :=
  let p := seed t
  walk p (evaluate d t) 9 (p.counts - 16 ^ p.head) p.head

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
