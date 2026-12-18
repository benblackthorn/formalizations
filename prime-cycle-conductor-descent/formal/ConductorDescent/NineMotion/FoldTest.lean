module

public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Testing two folded supports

The two rows use the same span and at most two distinct nonzero
radii away from the midpoint. Check the positions of their levels
before assigning positive weights summing to six on each row.
For a distance realized at least three times, the cost bound is
automatic. Only distances with two representations need weights.
-/

public section

namespace ConductorDescent.NineMotion.Fold

/-- The two radii can both be zero if neither is needed. -/
@[expose]
def pool (w r s : ℕ) : List ℕ :=
  ([0, w, r, w - r, s, w - s] ++ if w % 2 = 0 then [w / 2] else []).dedup

/-- Some parity splits into two different classes modulo four. -/
@[expose]
def hasSplit (L : List ℕ) : Bool :=
  L.any fun i => L.any fun j => i % 2 == j % 2 && i % 4 != j % 4

/-- The four required remainders on the first row. -/
@[expose]
def full (L : List ℕ) : Bool :=
  (List.range 4).all fun i => L.any fun j => j % 4 == i

/-- Candidate supports, with the endpoints in each row. -/
@[expose]
def supports (w r s : ℕ) : List (List ℕ) :=
  (pool w r s).sublists.filter fun L =>
    L.contains 0 && L.contains w && 3 ≤ L.length && hasSplit L

/-- Enumerate positive weights on the listed positions. -/
@[expose]
def assignments : List ℕ → ℕ → List (ℕ → ℕ)
  | [], n => if n = 0 then [fun _ => 0] else []
  | i :: L, n =>
    (List.range (n - L.length)).flatMap fun k =>
      (assignments L (n - (k + 1))).map fun f j => if j = i then k + 1 else f j

/-- One row must have three pentagons on each parity. -/
@[expose]
def half (L : List ℕ) (f : ℕ → ℕ) : Bool :=
  ((L.filter fun i => i % 2 == 1).map f).sum == 3

/-- The lower endpoints contributing at a fixed distance. -/
@[expose]
def origins (L : List ℕ) (d : ℕ) : List ℕ :=
  L.filter fun i => L.contains (i + d)

/-- Only the two-product distances will be tested with weights. -/
@[expose]
def doubles (w : ℕ) (L M : List ℕ) : List ℕ :=
  ((List.range w).map (· + 1)).filter fun d =>
    (origins L d).length + (origins M d).length == 2

/-- Count the weights in all pairs at the given distance. -/
@[expose]
def paid (L : List ℕ) (f : ℕ → ℕ) (d : ℕ) : ℕ :=
  ((origins L d).map fun i => f (i + d) + f i).sum

/-- The only possible nonprimitive exception needed in this test
is a pair on the four equally spaced levels. -/
@[expose]
def scaled (w : ℕ) (L M : List ℕ) : Bool :=
  w % 3 == 0 && (L ++ M).all fun i => i % (w / 3) == 0

/-- Reject an ordered pair of supports. -/
@[expose]
def reject (w : ℕ) (L M : List ℕ) : Bool :=
  L.length + M.length > 9 || scaled w L M ||
    (List.range w).any (fun k =>
      (origins L (k + 1)).length + (origins M (k + 1)).length == 1) ||
    (assignments L 6).all fun f =>
      (assignments M 6).all fun g =>
        f w + f 0 + (g w + g 0) < 7 || (!half L f && !half M g) ||
          (doubles w L M).any fun d => paid L f d + paid M g d < 7

/-- Try the full row first. -/
@[expose]
def atRadius (w s : ℕ) : Bool :=
  (List.range (s + 1)).all fun r =>
    let rows := supports w r s
    (rows.filter full).all fun L => rows.all fun M => reject w L M

/-- Check every pair of radii below the midpoint. -/
@[expose]
def check (w : ℕ) : Bool := (List.range ((w + 1) / 2)).all (atRadius w)

end ConductorDescent.NineMotion.Fold
