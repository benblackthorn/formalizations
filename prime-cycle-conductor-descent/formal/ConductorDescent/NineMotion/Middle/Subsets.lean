module

public import ConductorDescent.NineMotion.Middle.Seeds
public import ConductorDescent.NineMotion.Middle.Reading

/-!
# Proposing the five-element masks

Use one list for 24 free sites and one for 25. Insert zeroes
at the sites of the first mask. Each field is eighteen bits
wide so that it can also hold a weighted sum. Only its low
bit is used here.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

open Triples Lanes

/-- Two sizes and the corresponding binomial coefficients. -/
@[expose] def length (i : ℕ) := if i < 33 then 53130 else 42504

/-- Enumerate the subsets in increasing binary order. -/
def propose (n : Nat) : List (List Nat) := Id.run do
  let mut out := Array.replicate n 0
  let mut height := 0
  let mut next := Array.replicate n 0
  let mut j := 0
  for a in [:n] do
    for b in [:a] do
      for c in [:b] do
        for d in [:c] do
          for e in [:d] do
            for k in [a,b,c,d,e] do
              next := next.modify k (· ||| (1 <<< (18*j)))
            j := j+1
            if j == 256 then
              for k in [:n] do
                out := out.modify k (· ||| (next.getD k 0 <<< height))
              next := Array.replicate n 0
              height := height+18*256
              j := 0
  let mut columns := #[]
  for k in [:n] do
    let x := out.getD k 0 ||| (next.getD k 0 <<< height)
    let mut parts := []
    for r in [:x.log2/16384+1] do
      parts := (((x >>> (16384*r)) &&& (2^16384-1)) :: parts)
    columns := columns.push parts.reverse
  return columns.toList

/-- Candidate five-element masks on the 25 sites left by a seed of size four. -/
@[expose] def four : List (List ℕ) := eval% ((delta% propose) 25)
/-- Candidate five-element masks on the 24 sites left by a seed of size five. -/
@[expose] def five : List (List ℕ) := eval% ((delta% propose) 24)

/-- Count sites below j that are absent from seed i. -/
@[expose] def before (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if (seedColumn j).testBit i then before i j else before i j + 1

/-- Repeat the membership bit of site j in the seed across all candidate fields. -/
@[expose] def fixed (i j : ℕ) := OddCatalog.small (fun t =>
  if (seedColumn t).testBit i then stripe (length i) 18 else 0) j

/-- Membership at site j for each proposed partner, excluding all seed sites. -/
@[expose] def free (i j : ℕ) := OddCatalog.small (fun t =>
  if (seedColumn t).testBit i then 0 else
    let parts := (if i < 33 then four else five).getD (before i t) []
    parts.foldr (fun a b => a ||| (b <<< 16384)) 0 &&& stripe (length i) 18) j

/-- Read the second mask at a proposed index. -/
@[expose] def pick (i a : ℕ) := Triples.read (free i) (a*18)

variable {i a : ℕ} {x : Site}

theorem pick_mem : x ∈ pick i a ↔ (free i x.val).testBit (a*18) = true := mem_read

theorem apart (i a : ℕ) : Disjoint (seed i) (pick i a) := by
  apply Finset.disjoint_left.mpr
  intro t ht hz
  rw [seed,mem_read] at ht
  rw [pick_mem,free,OddCatalog.small_eq,ht] at hz
  simp at hz

theorem fixed_bit (ha : a < length i) :
    (fixed i x.val).testBit (a*18) = true ↔ x ∈ seed i := by
  rw [seed,mem_read,fixed,OddCatalog.small_eq]
  split
  · exact iff_of_true (one (by decide) ha) (by assumption)
  simp_all

end ConductorDescent.NineMotion.Middle.Rows
