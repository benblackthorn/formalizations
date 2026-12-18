module

public import Mathlib.Tactic.Eval

/-!
# Proposing six arrays of quadratics

The six batches use masks 175, 324, 324, 324, 325 and 326.
Their words are given here by the membership bits, with time
zero at the low end. For each code compute a basis by ordinary
row reduction and substitute it into every squared difference.
For mask 324 with mixed orientations use the seven differences
at opposite times as additional coordinates.

Each array has the 32 forms in increasing order, each written
as three consecutive bit planes in triangular order. These are
proposals only. Comparing all coefficients with the verified
construction is what allows their use to check separate ranges
of projective parameters.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Independently proposed triangular coefficient arrays. -/
@[expose]
def proposals : Array Nat := eval% (Id.run do
  let X := 204397837
  let Y := 332473075
  let Z := 474265457
  let masks := #[(402618335,402280062), (X,Y), (X,Y), (X,Y), (X,Z), (261461379,Z)]
  let mut out := #[]
  for id in [:masks.size] do
    let (x,y) := masks.getD id (0,0)
    let codes := if id = 2 then #[1,2,5,6] else if id = 3 ∨ id = 4 then #[3,4] else #[0,7]
    let n := if id = 2 then 65 else 58
    let mut data := 0
    for p in [:codes.size] do
      let c := codes.getD p 0
      let neg := decide (c ≥ 4)
      let zero := Array.replicate n 0
      let mut tests : Array (Array (Nat × Nat)) := Array.replicate 32 #[]
      let mut fixed := true
      let mut rows : Array (Array Nat) := #[]
      for i in [:58] do
        let b := i / 29
        let h := if b = 0 then x else y
        let a := i % 29
        if fixed && h.testBit a then
          rows := rows.push (zero.setIfInBounds i 1)
          fixed := false
        tests := tests.setIfInBounds b ((tests.getD b #[]).push (i,n))
        if h.testBit a then
          tests := tests.setIfInBounds (b + 2) ((tests.getD (b + 2) #[]).push (i,n))
        if h.testBit a != decide (b = 1 ∧ neg) then
          for t in [1:29] do
            let j := (a + t) % 29
            if h.testBit a != h.testBit j then
              let edges := (tests.getD (t + 3) #[]).push (i,29 * b + j)
              tests := tests.setIfInBounds (t + 3) edges
      for r in [:18] do
        let mut row := zero
        for (i,j) in tests.getD r #[] do
          row := row.setIfInBounds i ((row.getD i 0 + 1) % 5)
          row := row.setIfInBounds j ((row.getD j 0 + 4) % 5)
        rows := rows.push row
      for a in [:2] do
        let rev := c.testBit a
        let mut left := zero
        let mut right := zero
        for i in [:29] do
          for j in [:29] do
            let u := (29 + i - j) % 29
            let f := if u = 0 then 1 else if (u ^ 14 % 29 = 1) == (a = 0) then 2 else 4
            if y.testBit j then
              let r := if neg then 5 - f else f
              left := left.setIfInBounds i ((left.getD i 0 + r) % 5)
            if x.testBit (if rev then (29 - j) % 29 else j) then
              right := right.setIfInBounds i ((right.getD i 0 + 5 - f) % 5)
        for t in [:14] do
          let mut row := zero
          for j in [:29] do
            let i := if rev then j + t else 29 + t - j
            row := row.setIfInBounds j (left.getD (i % 29) 0)
            row := row.setIfInBounds (29 + j) (right.getD ((29 + t - j) % 29) 0)
          rows := rows.push row
      if n = 65 then
        for j in [:7] do
          let row := (zero.setIfInBounds (j + 1) 1).setIfInBounds (28 - j) 4
          rows := rows.push (row.setIfInBounds (58 + j) 4)
      let mut cols := #[]
      let mut free := #[]
      for j in [:n] do
        let mut k := cols.size
        while k < rows.size && (rows.getD k zero).getD j 0 == 0 do k := k + 1
        if k = rows.size then
          free := free.push j
        else
          let v := rows.getD k zero
          let f := #[0,1,3,2,4].getD (v.getD j 0) 0
          let lead := v.map fun s => s * f % 5
          rows := rows.setIfInBounds k (rows.getD cols.size zero)
          for i in [:rows.size] do
            if i = cols.size then
              rows := rows.setIfInBounds i lead
            else
              let mut u := rows.getD i zero
              let h := u.getD j 0
              if h != 0 then
                for l in [j:n] do
                  u := u.setIfInBounds l ((u.getD l 0 + (5 - h) * lead.getD l 0) % 5)
                rows := rows.setIfInBounds i u
          cols := cols.push j
      let d := free.size
      let blank := Array.replicate d 0
      let mut base := Array.replicate (n + 1) blank
      for i in [:cols.size] do
        let row := rows.getD i zero
        let values := free.map fun j => (5 - row.getD j 0) % 5
        base := base.setIfInBounds (cols.getD i 0) values
      for i in [:d] do
        base := base.setIfInBounds (free.getD i 0) (blank.setIfInBounds i 1)
      let count := d * (d + 1) / 2
      let stride := count * codes.size
      for r in [:32] do
        let mut form := Array.replicate count 0
        for (s,t) in tests.getD r #[] do
          let u := base.getD s blank
          let v := base.getD t blank
          let mut a := blank
          for i in [:d] do
            a := a.setIfInBounds i ((u.getD i 0 + 5 - v.getD i 0) % 5)
          let mut l := 0
          for i in [:d] do
            for j in [:i+1] do
              let z := (a.getD i 0) * (a.getD j 0) * (if i = j then 1 else 2)
              form := form.setIfInBounds l (form.getD l 0 + z)
              l := l + 1
        let mut nz := 0
        let mut two := 0
        let mut minus := 0
        for l in [:count] do
          let z := form.getD l 0 % 5
          let bit := 1 <<< (l * codes.size + p)
          if z != 0 then nz := nz ||| bit
          if z = 2 ∨ z = 3 then two := two ||| bit
          if z > 2 then minus := minus ||| bit
        let line := ((minus <<< stride ||| two) <<< stride) ||| nz
        data := data ||| (line <<< (r * 3 * stride))
    out := out.push data
  return out)

end ConductorDescent.DigitCheck
