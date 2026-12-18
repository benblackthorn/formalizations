module

public import ConductorDescent.NineMotion.Capacity.Columns
public import ConductorDescent.Applications.TripleProposal
import Mathlib.Util.TermReduce

/-!
# Proposing supports and lags

For every nine-hole mask, first find all small factors with enough
available sites. Repeatedly delete a lag where no small factor has
three incidences. Prefer a lag affected by many small factors. For
the remaining supports try four lags together. The later checks
establish coverage and every deletion directly from the columns.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

/-- The same seed columns as in the ternary mask check. -/
@[expose]
def initial (j : ℕ) : ℕ :=
  OddCatalog.small (fun i =>
    Triples.proposedColumn Triples.proposal.1 i &&& (2 ^ 12554 - 1)) j

/-- Each row gives a support, a chosen lag, and the initial nine-hole set. -/
@[expose]
def proposed : List (List ℕ) := eval% (Id.run do
  let full : ℕ := (1 <<< 29) - 1

  let rot (m n : ℕ) : ℕ := ((m <<< n) &&& full) ||| (m >>> (29 - n))

  let bits (m : ℕ) : List ℕ := (List.range 29).filter fun i => m.testBit i

  let readSeed (i : ℕ) (C : Array ℕ) : ℕ := Id.run do
    let mut x := 0
    for j in [:29] do
      if (C.getD j 0).testBit i then x := x ||| (1 <<< j)
    return x

  let firstMasks (C : Array ℕ) : Array (List ℕ) := Id.run do
    let S := C.map fun x => ((1 <<< 12554) - (1 <<< 183)) &&& (((1 <<< 12554) - 1) ^^^ x)
    let mut out := Array.replicate 12554 []
    for i in [:183] do
      let x := bits (readSeed i C)
      for d in [1:29] do
        let u := x.map fun j => j * d % 29
        let A := u.foldl (fun a j => a ||| (1 <<< j)) 0
        let slots := (List.range 29).map fun j =>
          u.foldl (fun a k => a &&& S.getD ((j + 29 - k) % 29) 0) ((1 <<< 12554) - 1)
        let mut b := Array.replicate 5 0
        for slot in slots do
          let mut carry := slot
          for j in [:5] do
            let old := b.getD j 0
            b := b.setIfInBounds j (old ^^^ carry)
            carry := carry &&& old
        let low := if x.length == 4 then 0 else b.getD 0 0
        let mut z := b.getD 4 0 ||| (b.getD 3 0 &&& (b.getD 2 0 ||| b.getD 1 0 ||| low))
        while z > 0 do
          let j := z.log2
          out := out.modify j (fun xs => A :: xs)
          z := z - (1 <<< j)
    return out

  let available (S : ℕ) (words : List ℕ) : List (ℕ × ℕ) := Id.run do
    let mut out := []
    for x in words do
      let a := bits x
      let y := a.foldl (fun b j => b &&& rot S j) full
      if 14 ≤ a.length + (bits y).length then out := (x, y) :: out
    return out

  let step (S : ℕ) (pairs : List (ℕ × ℕ)) : ℕ := Id.run do
    let mut high := 0
    let mut counts := Array.replicate 29 0
    for (x, y) in pairs do
      let mut one := 0
      let mut two := 0
      for j in bits x do
        let z := rot y (29 - j)
        high := high ||| (two &&& z)
        two := two ||| (one &&& z)
        one := one ||| z
      for j in bits one do counts := counts.modify j (· + 1)
    let mut t := 29
    for j in bits (S ^^^ high) do
      if t == 29 || counts.getD j 0 > counts.getD t 0 then t := j
    return t

  let chain (start : ℕ) (masks : List ℕ) : Array ℕ × ℕ := Id.run do
    let mut S := start
    let mut words := masks
    let mut trace := #[]
    for _ in [:29] do
      let pairs := available S words
      if pairs.isEmpty then return (trace.push S, 0)
      let t := step S pairs
      if t == 29 then return (trace.push S, S)
      trace := trace.push (S + (t <<< 29))
      S := S ^^^ (1 <<< t)
      words := pairs.map Prod.fst
    return (trace.push S, S)

  let branches (S : ℕ) (masks : List ℕ) : Array (Array ℕ) := Id.run do
    let pairs := available S masks
    let mut children := Array.replicate 29 #[]
    let mut keep := #[]
    for j in bits S do
      let (trace, stop) := chain (S ^^^ (1 <<< j)) masks
      if stop == 0 && trace.size ≤ 4 then
        keep := keep.push j
        let endRow := trace.getD (trace.size - 1) 0
        children := children.setIfInBounds j
          (#[S + (j <<< 29)] ++ trace ++ Array.replicate (4 - trace.size) endRow)
    let data := pairs.map fun p => (Array.range 29).map fun t =>
      (bits ((rot p.1 t) &&& p.2)).length
    for a in keep do
      for b in keep do
        if b < a then continue
        for c in keep do
          if c < b then continue
          for d in keep do
            if d < c then continue
            if data.all (fun m => m.getD a 0 + m.getD b 0 + m.getD c 0 + m.getD d 0 < 10)
                then return #[a,b,c,d].map (fun j => children.getD j #[])
    return #[]

  let pack (words : Array ℕ) : List (List ℕ) := Id.run do
    let mut out := []
    for j in [:63] do
      let mut digits := []
      let mut x := 0
      for i in [:words.size] do
        if (words.getD i 0).testBit j then x := x ||| (1 <<< (i % 4096))
        if (i + 1) % 4096 == 0 then
          digits := x :: digits
          x := 0
      if words.size % 4096 != 0 then digits := x :: digits
      out := digits.reverse :: out
    return out.reverse

  let bank := (delta% Triples.proposal).1
  let C := (Array.range 29).map fun j =>
    (bank.getD j []).foldr (fun x y => x ||| (y <<< 8192)) 0
  let masks := firstMasks C
  let mut source := #[]
  for j in [183:12554] do
    source := source.push (readSeed j C, j)
  let mut tailRows := #[]
  let mut groups := #[]
  for (s, j) in source.qsort (fun x y => x.1 < y.1) do
    let small := masks.getD j []
    let (trace, stop) := chain (full ^^^ s) small
    for r in trace do tailRows := tailRows.push (r + (s <<< 34))
    if stop != 0 then groups := groups.push (branches stop small)
  let mut rows := #[]
  for k in [:5] do
    for j in [:4] do
      for g in groups do rows := rows.push ((g.getD j #[]).getD k 0)
  return pack (rows ++ tailRows))

end ConductorDescent.NineMotion.Capacity
