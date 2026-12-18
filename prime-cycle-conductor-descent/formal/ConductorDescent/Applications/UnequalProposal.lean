module

public import Mathlib.Tactic.Eval

/-!
# Proposed differences on the five-set anchors

The skew equations and the zero mass form fifteen rows.
Try zero and both signs at each free position. The proof
checks membership, ordering and coverage directly from
the resulting columns.
-/

public section

namespace ConductorDescent.Unequal

/-- Signed supports and anchor, grouped by their sizes and symmetry. -/
@[expose]
def pieces : List (List Nat) := eval% (Id.run do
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
  for k in [5] do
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
        data := data ||| (((x >>> j) &&& 1) <<< (i % 4096))
        if (i + 1) % 4096 == 0 then
          digits := data :: digits
          data := 0
      if words.size % 4096 != 0 then digits := data :: digits
      out := digits.reverse :: out
    return out.reverse
  let pop := fun c => sizes.getD (c &&& low) 0 + sizes.getD (c >>> 15) 0
  let ones := 0x111111111111111
  let plus := fun x y =>
    let z := x + y
    z - (((z + 3 * ones) &&& (8 * ones)) >>> 3) * 5
  let neg := fun x => plus (5 * ones - x) 0
  let mut solutions := #[]
  for value in ordered do
    let a := value &&& full
    let sym := (value >>> 29) &&& 1
    let mut matrix := #[]
    let mut sites := #[]
    for i in [:29] do
      if a >>> i &&& 1 == 0 then
        let mut c := 1 <<< 56
        for j in [1:15] do
          let x := a >>> ((i + j) % 29) &&& 1
          let y := a >>> ((i + 29 - j) % 29) &&& 1
          c := c ||| (((5 + x - y) % 5) <<< (4 * j - 4))
        matrix := matrix.push c
        sites := sites.push (1 <<< i)
    let mut pivots := #[]
    let mut live := 15 * ones
    for j in [:matrix.size] do
      let x := matrix.getD j 0 &&& live
      let mut h := 60
      for p in [:15] do
        if x >>> (4 * p) &&& 15 != 0 then
          h := 4 * p
          break
      pivots := pivots.push h
      if h != 60 then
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
    let mut values := #[0]
    for q in [:matrix.size] do
      if pivots.getD q 60 != 60 then continue
      let mut code := 0
      let mut t := 0
      for p in [:matrix.size] do
        let j := matrix.size - 1 - p
        let e := pivots.getD j 60
        let c := matrix.getD j 0
        let mut value := 0
        if e == 60 then
          if j == q then value := 1
        else
          let u := c >>> e &&& 15
          let x := t >>> e &&& 15
          value := ((5 - x) * (u * u * u)) % 5
          code := code ||| (value <<< e)
        for _ in [:value] do
          t := plus t c
      let double := neg code
      let size := values.size
      for c in [code, double] do
        for i in [:size] do
          values := values.push (plus c (values.getD i 0))
    for w in [:values.size] do
      let z := values.getD w 0
      if z &&& (2 * ones) != 0 then continue
      let mut h := w
      let mut single := 0
      let mut double := 0
      for j in [:matrix.size] do
        let e := pivots.getD j 60
        let mut v := z >>> e &&& 15
        if e == 60 then
          v := if h % 3 == 2 then 4 else h % 3
          h := h / 3
        if v == 1 then single := single + sites.getD j 0
        if v == 4 then double := double + sites.getD j 0
      let p := pop single
      let q := pop double
      if q ≤ 5 && (p == q || p == q + 5 || p == q + 10) && p > 0 then
        let reverse := if p == q && single > double then 1 else 0
        let tag := 128 * p + 4 * q + 2 * sym + reverse
        let triple := single + (double <<< 29) + (a <<< 58)
        solutions := solutions.push (triple + (tag <<< 87))
  return pack solutions.qsort 87)

end ConductorDescent.Unequal
