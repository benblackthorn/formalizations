module

public import ConductorDescent.NineMotion.Unequal.Digits
public import ConductorDescent.Applications.OddPop
public import ConductorDescent.Applications.TwinProposal

/-!
# Counting possible large products

Use the canonical ten-site masks. Center a set of either four
or five absent lags by translating the other factor. It must
then lie in the complement of the differences of the ten-site
mask and the absent lags.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open OddCatalog

/-- The proposed list of centered sets of four or five absent lags. -/
@[expose]
def missingMasks : List (List ℕ) := eval% (Id.run do
  let mut rows := #[]
  for a in [:29] do
    for b in [a+1:29] do
      for c in [b+1:29] do
        let x := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
        let d := (116 - a - b - c) % 29
        if c < d then rows := rows.push (x ||| (1 <<< d))
        for e in [c+1:29] do
          let f := (116 - a - b - c - e) % 29
          if e < f then rows := rows.push (x ||| (1 <<< e) ||| (1 <<< f))
  rows := rows.qsort
  let mut out := []
  for j in [:29] do
    let mut x := 0
    for i in [:rows.size] do
      if (rows.getD i 0).testBit j then x := x ||| (1 <<< i)
    out := [x &&& ((1 <<< 4096) - 1), x >>> 4096] :: out
  return out.reverse)

/-- One site in every proposed set of holes. -/
@[expose]
def hole (j : ℕ) : ℕ := small (fun i => ColumnBank.column missingMasks i) j

/-- Membership columns of the canonical ten-site masks. -/
@[expose]
def ten (j : ℕ) : ℕ :=
  small (fun i => ColumnBank.column Twin.table.1 i &&& (2 ^ 24739 - 1)) j

/-- The actual list of holes at a given address. -/
@[expose]
def missing (i : ℕ) := (List.range 29).filter fun j => (hole j).testBit i

/-- The ten-site masks that forbid position j in the other factor. -/
@[expose]
def blocked (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | h :: hs => ten ((j+h)%29) ||| blocked j hs

/-- Availability of each site against the given set of holes. -/
@[expose]
def positions (hs : List ℕ) : List ℕ :=
  (List.range 29).map fun j => outside 24739 (blocked j hs)

/-- Count the possible subsets of a fixed number of available positions. -/
@[expose]
def term (xs : List ℕ) (b j : ℕ) : ℕ :=
  pop (exactly 24739 xs 5 (b+j)) * (b+j).choose b

/-- The other factor needs ten sites with four holes and nine with five. -/
@[expose]
def countAt (i : ℕ) : ℕ :=
  let hs := missing i
  total (term (positions hs) (14 - hs.length)) 7

/-- Number of possible triples for a consecutive block of sets of holes. -/
@[expose]
def census (a n : ℕ) : ℕ := total (fun k => countAt (a+k)) n

end ConductorDescent.NineMotion.Unequal
