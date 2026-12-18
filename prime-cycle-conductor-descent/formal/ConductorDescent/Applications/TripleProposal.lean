module

public import Mathlib.Tactic.Eval

/-!
# Proposed ternary masks

The first list holds 29 membership columns for the starting
masks. The second gives the two masks, the role of the middle
digit, a sign and a dilation for each proposed record.

Elimination uses fourteen four-bit fields, one per lag, only to
obtain proposed solutions. The coverage and comparisons are
checked independently of this procedure.
-/

public section

namespace ConductorDescent.Triples

/-- Two proposed lists in column order. -/
@[expose]
def proposal : List (List Nat) × List (List Nat) := eval% (Id.run do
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
      high := high.setIfInBounds j ((high.getD j #[]).push (i <<< 15))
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
  for k in [4, 5, 9] do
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
          if least then
            let side := if image 28 i j == m then 1 else 0
            masks := masks.push (((2 * k + side) <<< 29) + m)
  let ordered := masks.qsort
  let pack := fun (words : Array Nat) (depth : Nat) => Id.run do
    let mut out := []
    for j in [:depth] do
      let mut digits := []
      let mut data := 0
      for i in [:words.size] do
        let x := words.getD i 0
        data := data ||| (((x >>> j) &&& 1) <<< (i % 8192))
        if (i + 1) % 8192 == 0 then
          digits := data :: digits
          data := 0
      if words.size % 8192 != 0 then digits := data :: digits
      out := digits.reverse :: out
    return out.reverse
  let pop := fun c => sizes.getD (c &&& low) 0 + sizes.getD (c >>> 15) 0
  let ones := 0x11111111111111
  let plus := fun x y =>
    let z := x + y
    z - (((z + 3 * ones) &&& (8 * ones)) >>> 3) * 5
  let neg := fun x => plus (5 * ones - x) 0
  let mut solutions := #[]
  for value in ordered do
    let k := value >>> 30
    let a := value &&& full
    let mut matrix := #[]
    let mut sites := #[]
    for i in [:29] do
      if a >>> i &&& 1 == 0 then
        let mut c := 0
        for j in [1:15] do
          let x := a >>> ((i + j) % 29) &&& 1
          let y := a >>> ((i + 29 - j) % 29) &&& 1
          c := c ||| (((5 + x - y) % 5) <<< (4 * j - 4))
        matrix := matrix.push c
        sites := sites.push (1 <<< i)
    let mut pivots := #[]
    let mut live := 15 * ones
    let mut free := 0
    for j in [:matrix.size] do
      let x := matrix.getD j 0 &&& live
      let mut h := 56
      for p in [:14] do
        if x >>> (4 * p) &&& 15 != 0 then
          h := 4 * p
          break
      pivots := pivots.push h
      if h == 56 then
        free := free + 1
      else
        let y := x >>> h &&& 15
        live := live - (15 <<< h)
        let a' := x - (y <<< h)
        let b' := plus a' a'
        let mut z := Array.replicate 5 0
        z := z.setIfInBounds y (neg a')
        z := z.setIfInBounds (2 * y % 5) (neg b')
        z := z.setIfInBounds (3 * y % 5) b'
        z := z.setIfInBounds (5 - y) a'
        for r in [j+1:matrix.size] do
          let t := matrix.getD r 0
          matrix := matrix.setIfInBounds r (plus t (z.getD ((t >>> h) &&& 15) 0))
    for w in [:2^free] do
      let mut h := w
      let mut t := 0
      let mut b := 0
      let mut good := true
      for p in [:matrix.size] do
        let j := matrix.size - 1 - p
        let e := pivots.getD j 56
        let col := matrix.getD j 0
        if e == 56 then
          let skip := h % 2 == 0
          h := h / 2
          if skip then continue
        else
          let x := t >>> e &&& 15
          if x == 0 then continue
          if x + (col >>> e &&& 15) != 5 then
            good := false
            break
        b := b ||| sites.getD j 0
        t := plus t col
      if good then
        let l := pop b
        let r := 29 - k - l
        if k ≤ l && k ≤ r && (l % 5 == 0 || l % 5 == 4) && (r % 5 == 0 || r % 5 == 4) then
          solutions := solutions.push (a + (b <<< 29))
  let mut orders := #[#[]]
  for d in [1:15] do
    let mut m := #[]
    for j in [1:11] do
      let t := j * d % 29
      m := m.push (min t (29 - t))
    orders := orders.push m
  let mut rows := #[]
  for raw in solutions do
    let a := raw &&& full
    let b := raw >>> 29
    let q := #[a, b, full ^^^ a ^^^ b]
    for r in [:3] do
      let s := q.getD r 0
      let t := q.getD ((r + 1) % 3) 0
      let u := q.getD ((r + 2) % 3) 0
      let mut x := #[0]
      let mut y := #[0]
      for d in [1:15] do
        let j := pop (s &&& rot (full ^^^ s) d) % 5
        let l := pop (t &&& rot u d) % 5
        x := x.push (5 * j + l)
        y := y.push (5 * ((5 - l) % 5) + (5 - j) % 5)
      let mut best := 2 ^ 60
      let mut first := 25
      for d in [1:15] do
        let leastFirst := min (x.getD d 0) (y.getD d 0)
        if first < leastFirst then continue
        first := leastFirst
        let mut pos := 0
        let mut rev := 0
        for h in orders.getD d #[] do
          pos := 25 * pos + x.getD h 0
          rev := 25 * rev + y.getD h 0
        best := min best (min (pos * 32 + d) (rev * 32 + d + 16))
      let pair := (best >>> 5, raw + (r <<< 58))
      rows := rows.push (pair, best % 32)
  let sorted := rows.qsort fun a b => a.1.1 < b.1.1 ||
    (a.1.1 == b.1.1 && a.1.2 < b.1.2)
  let records := sorted.map fun r => r.1.2 + (r.2 <<< 60)
  return (pack ordered 29, pack records 65))

/-- Decode a single field of the larger bank in base 2⁸¹⁹². -/
@[expose]
def proposedColumn (bank : List (List Nat)) (i : Nat) :=
  (bank.getD i []).foldr (fun x y => x ||| (y <<< 8192)) 0

end ConductorDescent.Triples
