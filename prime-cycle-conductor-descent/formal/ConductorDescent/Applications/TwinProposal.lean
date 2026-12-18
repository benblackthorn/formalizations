module

public import Mathlib.Tactic.Eval

/-!
# Proposals for the common reflected masks

First list centred ten-sets, with a preliminary linear
elimination used to group them by the number of free sites.
Then list triples of sets. The second and third give the
sites carrying one and two in a proposed sum of two masks.

These columns are proposals. Later checks determine their
membership, order and coverage without using any property
of the computation below.
-/

public section

namespace ConductorDescent.Twin

/-- Two blocks of candidate columns. -/
@[expose]
def table : List (List Nat) × List (List Nat) := eval% (Id.run do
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
  for k in [10] do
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
  let ones := 0x11111111111111
  let plus := fun x y =>
    let z := x + y
    z - (((z + 3 * ones) &&& (8 * ones)) >>> 3) * 5
  let neg := fun x => plus (5 * ones - x) 0
  let mut seeds := #[]
  let mut solutions := #[]
  let item := fun a b c => a + (b <<< 29) + (c <<< 58) + (pop b <<< 87)
  for value in ordered do
    let a := value &&& full
    if value >>> 29 &&& 1 != 0 then
      seeds := seeds.push (a + (10 <<< 29))
      let mut parts := #[0]
      for i in [1:15] do
        if a >>> i &&& 1 == 0 then
          let pair := (1 <<< i) + (1 <<< (29 - i))
          for j in [:parts.size] do
            parts := parts.push (pair + parts.getD j 0)
      for y in parts do
        let mass := pop y
        if mass == 8 then solutions := solutions.push (item a (y + 1) 0)
        if mass == 4 then
          solutions := solutions.push (item a 1 y)
          for j in [1:15] do
            if (a + y) >>> j &&& 1 == 0 then
              let d := (1 <<< j) + (1 <<< (29 - j))
              solutions := solutions.push (item a (y + 1) d)
      continue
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
    seeds := seeds.push (a + (free <<< 29))
    let mut values := #[0]
    for q in [:matrix.size] do
      if pivots.getD q 56 != 56 then continue
      let mut code := 0
      let mut t := 0
      for p in [:matrix.size] do
        let j := matrix.size - 1 - p
        let e := pivots.getD j 56
        let c := matrix.getD j 0
        let mut value := 0
        if e == 56 then
          if j == q then value := 1
        else
          let u := c >>> e &&& 15
          let x := t >>> e &&& 15
          value := ((5 - x) * (u * u * u)) % 5
          code := code ||| (value <<< e)
        for _ in [:value] do
          t := plus t c
      let double := plus code code
      let size := values.size
      for c in [code, double] do
        for i in [:size] do
          values := values.push (plus c (values.getD i 0))
    for w in [:values.size] do
      let z := values.getD w 0
      if ((z >>> 2) ||| (z &&& (z >>> 1))) &&& ones != 0 then continue
      let mut h := w
      let mut single := 0
      let mut double := 0
      for j in [:matrix.size] do
        let e := pivots.getD j 56
        let mut v := z >>> e &&& 15
        if e == 56 then
          v := h % 3
          h := h / 3
        if v == 1 then single := single + sites.getD j 0
        if v == 2 then double := double + sites.getD j 0
      if pop single + 2 * pop double == 9 then
        solutions := solutions.push (item a single double)
  return (pack seeds.qsort 29, pack solutions.qsort 87))

end ConductorDescent.Twin
