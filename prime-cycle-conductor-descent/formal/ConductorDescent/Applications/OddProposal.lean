module

public import ConductorDescent.Applications.ColumnBank
import Mathlib.Util.TermReduce

/-!
# A proposed list of centered masks

The generator below produces two lists of columns during elaboration.
It stores thirty columns, the twenty-nine membership bits and a sign.
Each column has one bit per proposed mask. The kernel checks the list
independently of the generation, including validity, order, orbit
coverage, and all possible opposite pairs.

The two halves of the time interval are first matched by cardinality
and sum of sites modulo twenty-nine. Multiplication by time units
selects one member of each orbit. Sort the signed autocorrelations
lexicographically, breaking ties by sign and by the membership word.
A second pass proposes the matching triples with their masks. Each
82-bit record stores the masks in two 29-bit fields followed by a
multiplier, an offset and the index of the first mask.
-/

public section

namespace ConductorDescent.OddCatalog

/-- Proposed columns and matching records. -/
@[expose]
def proposal : List (List Nat) := eval% (Id.run do
  let full := 2 ^ 29 - 1
  let low := 2 ^ 15 - 1
  let rot := fun (i n : Nat) => ((i <<< n) &&& full) ||| (i >>> (29 - n))
  let mut sizes := #[0]
  let mut centers := #[0]
  let mut high : Array (Array Nat) := Array.replicate (15 * 29) #[]
  for i in [:32768] do
    if i > 0 then
      centers := centers.push ((centers.getD (i / 2) 0 + sizes.getD (i / 2) 0) % 29)
      sizes := sizes.push (sizes.getD (i / 2) 0 + i % 2)
    if i < 16384 then
      let c := sizes.getD i 0
      let j := 29 * c + (centers.getD i 0 + 15 * c) % 29
      let part := high.getD j #[]
      high := high.setIfInBounds j (part.push (i <<< 15))
  let mut left := #[#[]]
  let mut right := #[#[]]
  for d in [1:29] do
    let mut a := #[0]
    let mut b := #[0]
    for i in [1:32768] do
      let item := rot (a.getD (i / 2) 0) d + i % 2
      a := a.push item
      if i < 16384 then b := b.push (rot item (15 * d % 29))
    left := left.push a
    right := right.push b
  let image := fun d i j => (left.getD d #[]).getD i 0 + (right.getD d #[]).getD j 0
  let mut masks := #[]
  for k in [5, 10, 15, 20, 25] do
    for i in [:32768] do
      let c := sizes.getD i 0
      if c ≤ k && k ≤ c + 14 then
        let idx := 29 * (k - c) + (29 - centers.getD i 0) % 29
        for h in high.getD idx #[] do
          let j := h >>> 15
          let m := i + h
          let mut least := true
          for d in [2:29] do
            if image d i j < m then
              least := false
              break
          if least then masks := masks.push m
  let mut order : Array (Array Nat) := #[#[]]
  for d in [1:15] do
    let mut a := #[]
    for x in [1:15] do
      let y := d * x % 29
      a := a.push (min y (29 - y))
    order := order.push a
  let mut inverses := #[0]
  for d in [1:15] do
    for a in [1:29] do
      if d * a % 29 == 1 then inverses := inverses.push a
  let mut items := #[]
  for m in masks do
    let i := m &&& low
    let j := m >>> 15
    let mut row := #[0]
    for t in [1:15] do
      let c := m &&& rot m t
      row := row.push ((sizes.getD (c &&& low) 0 + sizes.getD (c >>> 15) 0) % 5)
    let mut best := 2 ^ 63 - 1
    let mut first := 5
    for d in [1:15] do
      let start := row.getD d 0
      let leastFirst := min start ((5 - start) % 5)
      if first < leastFirst then continue
      first := leastFirst
      let mut pos := 0
      let mut neg := 0
      for t in order.getD d #[] do
        let r := row.getD t 0
        pos := 5 * pos + r
        neg := 5 * neg + (5 - r) % 5
      let a := inverses.getD d 0
      let least := min (image a i j) (image (29 - a) i j)
      let front := min (2 * pos) (2 * neg + 1)
      best := min best ((front <<< 29) + least)
    items := items.push best
  let sorted := items.qsort
  let w := sorted.size
  let mut out := 0
  for c in [:30] do
    let mut data := 0
    for i in [:w] do
      let x := sorted.getD (w - 1 - i) 0
      data := 2 * data + ((x >>> (29 - c)) &&& 1)
      if (i + 1) % 1024 == 0 then
        out := (out <<< 1024) + data
        data := 0
    out := (out <<< (w % 1024)) + data
  let mut records := #[]
  let overlap := fun x t =>
    let c := x &&& rot x t
    sizes.getD (c &&& low) 0 + sizes.getD (c >>> 15) 0
  for i in [:w] do
    let a := sorted.getD i 0
    let x := a &&& full
    for k in [:4] do
      if i + k ≥ w then break
      let b := sorted.getD (i + k) 0
      if a >>> 30 != b >>> 30 then break
      let z := b &&& full
      let mut used := #[]
      for d in [1:15] do
        let u := inverses.getD d 0
        let y := image u (z &&& low) (z >>> 15)
        let mut ok := true
        for t in [1:15] do
          if (overlap x t + overlap y t) % 5 != 0 then
            ok := false
            break
        if ok && !used.contains y then
          let h := i * 64 + k * 16 + d
          records := records.push (((h <<< 29) + y) <<< 29 ||| x)
          used := used.push y
          used := used.push (image (29 - u) (z &&& low) (z >>> 15))
  let mut packed := 0
  for j in [:records.size] do
    packed := (packed <<< 82) + records.getD (records.size - 1 - j) 0
  return (delta% ColumnBank.split) w 30 out ++
    (delta% ColumnBank.split) 2624 11 packed)

end ConductorDescent.OddCatalog
