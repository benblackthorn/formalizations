module

public import ConductorDescent.Applications.LowAudit

/-!
# Proposing wide rows by unordered partitions

Start with the centred zero classes up to multiplication by a time
unit. Form all unordered partitions of the complement into two or
three blocks with allowed sizes. The zero-bin signature proposes
a unit and a window before any digit assignments are needed.
The first nonzero skew then proposes a digit multiplier.

The resulting order and multiplicities are checked from the row
columns alone. In particular no completeness argument depends on
the construction of these proposed partitions.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

/-- Proposed banks for successive half-open intervals of signatures. -/
@[expose]
def proposal (start : Nat) (ends : List Nat) : List (Nat × List (List Nat)) :=
  if ends.isEmpty then [] else Id.run do
    let mut index := Array.replicate 262144 0
    let mut finish := start
    let mut windows := 0
    for stop in ends do
      for i in [finish:stop] do index := index.setIfInBounds i windows
      windows := windows+1
      finish := stop
    let full := 2^19-1
    -- The powers of four in the time field, in reverse order.
    let inverse := #[1,5,6,11,17,9,7,16,4]
    let mut moves := #[]
    for a in [:19] do
      let mut lo := #[0]
      let mut hi := #[0]
      for i in [1:1024] do
        let j := i &&& (i-1)
        let k := (i-j).log2
        lo := lo.push (lo.getD j 0 + (1 <<< ((a*k)%19)))
        hi := hi.push (hi.getD j 0 + (1 <<< ((a*(k+10))%19)))
      moves := moves.push (lo,hi)
    let image := fun a x =>
      let m := moves.getD a (#[],#[])
      m.1.getD (x &&& 1023) 0 + m.2.getD (x >>> 10) 0
    let mut powers := #[0]
    let mut opp := #[0]
    let mut sums := #[0]
    let mut sizes := #[0]
    for i in [1:32768] do
      let y := i / 2
      sizes := sizes.push (sizes.getD y 0 + i%2)
      if i < 1024 then
        sums := sums.push (sums.getD y 0 + sizes.getD y 0)
        powers := powers.push ((powers.getD y 0 <<< 5) + i%2)
        opp := opp.push ((opp.getD y 0 >>> 5) + ((i%2) <<< 90))
    let pow := fun x => powers.getD (x &&& 1023) 0 + (powers.getD (x >>> 10) 0 <<< 50)
    let inv := fun x => opp.getD (x &&& 1023) 0 + (opp.getD (x >>> 10) 0 >>> 50)
    let field := 2^45-1
    let ones := field/31
    let same := fun x =>
      let q := pow x * inv x
      (q + (q >>> 95)) &&& field
    -- Autocorrelation is unchanged by reversing time. Insert the nine
    -- lags in the order 1,4,3,7,9,2,8,6,5, reading either sign.
    let mut c₀ := #[]
    let mut c₁ := #[]
    let mut c₂ := #[]
    let mut triples := #[]
    let classOf := fun x => if x == 4 then 0 else if x == 0 || x == 3 then 1 else 2
    for i in [:32768] do
      let x := (i &&& 31)%5
      let y := ((i >>> 5) &&& 31)%5
      let z := (i >>> 10)%5
      triples := triples.push (x + 8*y + 64*z)
      let p := classOf x
      let q := classOf y
      let r := classOf z
      c₀ := c₀.push (p + (q <<< 10) + (r <<< 4))
      c₁ := c₁.push ((p <<< 2) + (q <<< 16) + (r <<< 14))
      c₂ := c₂.push ((p <<< 6) + (q <<< 12) + (r <<< 8))
    let collapse := fun x =>
      triples.getD (x &&& 32767) 0 + (triples.getD ((x >>> 15) &&& 32767) 0 <<< 9) +
        (triples.getD (x >>> 30) 0 <<< 18)
    let mut good := Array.replicate 262144 0
    let rotate := fun x k => (x >>> (2*k)) ||| ((x <<< (18-2*k)) &&& 262143)
    for x in [:262144] do
      if x &&& (x >>> 1) &&& 87381 != 0 then continue
      let mut found := 0
      if x == rotate x 3 then
        for k in [:9] do
          let a := rotate x k
          if start ≤ a && a < finish then found := found ||| (1 <<< k)
      else
        let mut best := x
        let mut winner := 0
        for k in [1:9] do
          let a := rotate x k
          if a < best then
            winner := k
            best := a
        if start ≤ best && best < finish then found := 1 <<< winner
      good := good.setIfInBounds x found
    -- All unordered partitions of either ten or fifteen positions
    -- into two or three nonempty blocks of size five or ten.
    let mut ten := #[]
    let mut fifteen := #[]
    for x in [1:32768] do
      if sizes.getD x 0 != 5 then continue
      fifteen := fifteen.push (x + ((32767-x) <<< 15))
      if x%2 == 0 then continue
      if x < 1024 then ten := ten.push (x + ((1023-x) <<< 15))
      let y := 32767-x
      let rest := y &&& (y-1)
      let mut v := rest
      for _ in [:512] do
        if sizes.getD v 0 == 4 then
          fifteen := fifteen.push (x + ((v+y-rest) <<< 15))
        v := (v-1) &&& rest
    let encode := fun (d m : Nat) =>
      if d == 1 then m else if d == 2 then m <<< 19 else
      if d == 3 then m + (m <<< 19) else m <<< 38
    let mut grouped := Array.replicate windows #[]
    for z in [1:full+1] do
      let lo := z &&& 1023
      let hi := z >>> 10
      let n := sizes.getD hi 0
      let size := n + sizes.getD lo 0
      if size != 4 && size != 9 then continue
      if (sums.getD lo 0 + sums.getD hi 0 + 10*n)%19 != 0 then continue
      let mut first := true
      for t in [2:19] do
        if image t z < z then
          first := false
          break
      if !first then continue
      let base := same z
      let mut images := #[0]
      for j in [:19] do
        if z.testBit j then continue
        for k in [:images.size] do images := images.push (images.getD k 0 + (1 <<< j))
      let mut corr := #[]
      for k in [:images.size] do
        let a := sizes.getD k 0
        corr := corr.push (if a == 5 || a == 10 then same (images.getD k 0) else 0)
      let plans := if size == 4 then fifteen else ten
      for plan in plans do
        let a := plan &&& 32767
        let b := plan >>> 15
        let c := images.size-1-a-b
        let h := base + corr.getD a 0 + corr.getD b 0 + corr.getD c 0
        let code := c₀.getD (h &&& 32767) 0 + c₁.getD ((h >>> 15) &&& 32767) 0 +
          c₂.getD (h >>> 30) 0
        let chosen := good.getD code 0
        if chosen == 0 then continue
        for k in [:9] do
          if !chosen.testBit k then continue
          let bank := index.getD (rotate code k) 0
          let t := inverse.getD k 1
          let r := if image t z ≤ image (19-t) z then t else 19-t
          let x := image r (images.getD a 0)
          let y := image r (images.getD b 0)
          let w := image r (images.getD c 0)
          let Z := image r z
          let u := pow Z + (pow x <<< 190)
          let v := inv Z + (inv x <<< 760)
          let startY := pow y
          let backY := inv y
          let startW := pow w
          let backW := inv w
          -- Test one scaling of each label assignment. The skew
          -- proposes the normalizing multiplier when nonzero.
          for f in [2:5] do
            let U := u + (startY <<< (190*f))
            let V := v + (backY <<< (190*(5-f)))
            for g in [2:5] do
              if g == f then continue
              let p := (U + (startW <<< (190*g))) * (V + (backW <<< (190*(5-g))))
              let q := p + (p >>> 950)
              let row := q + (q >>> 95)
              let slice := fun j => (row >>> (190*j)) &&& field
              let h₀ := collapse (slice 0)
              let h₀' := collapse (23*ones-slice 0)
              let left := collapse (slice 1)
              let right := collapse (slice 4)
              let d := left ^^^ right
              let offset := 3 * (((d ^^^ (d &&& (d-1))).log2)/3)
              let h₁ := (left >>> offset) &&& 7
              let h₂ := (right >>> offset) &&& 7
              let scale := (h₁+5-h₂)%5
              for m in [1:5] do
                if scale != 0 && m != scale then continue
                let l := if m == 2 then 3 else if m == 3 then 2 else m
                let s := slice l
                let t := slice (5-l)
                let h1 := h₀ + (collapse s <<< 27) + (collapse t <<< 54)
                let h2 := h₀' + (collapse (25*ones-t) <<< 27) +
                  (collapse (25*ones-s) <<< 54)
                let tag := (min h1 h2)*2 + (if h1 > h2 then 1 else 0)
                let bits := encode m x + encode ((m*f)%5) y + encode ((m*g)%5) w
                let x := (tag <<< 57)+bits
                grouped := grouped.modify bank (fun arr => arr.push x)
              if c == 0 then break
    let pack := fun (arr : Array Nat) => Id.run do
      -- Some zero masks have a nontrivial stabilizer.
      let order := arr.qsort
      let mut sorted := #[]
      let mut last := 0
      for x in order do
        if x == last then continue
        sorted := sorted.push x
        last := x
      -- Swap the row and column address bits within 64 by 64 squares.
      let square := 2^4096 - 1
      let mut swaps := #[]
      for s in [1, 2, 4, 8, 16, 32] do
        let mask := (square / (2^(64*s)+1)) &&& ((square / (2^s+1)) <<< s)
        swaps := swaps.push (63*s,mask)
      let rowMask := 2^57 - 1
      let strip := 2^64 - 1
      let mut panels := #[]
      for j in [:(sorted.size+63)/64] do
        let mut x := 0
        for i in [:64] do
          x := x ||| ((sorted.getD (64*j+i) 0 &&& rowMask) <<< (64*i))
        for (s,m) in swaps do
          let change := (x ^^^ (x >>> s)) &&& m
          x := x ^^^ change ^^^ (change <<< s)
        panels := panels.push x
      -- Write columns little-endian in digits of 4096 bits.
      let mut out := []
      for j in [:57] do
        let mut data := 0
        let mut digits := []
        for i in [:panels.size] do
          let x := (panels.getD i 0 >>> (64*j)) &&& strip
          data := data ||| (x <<< (64*(i%64)))
          if (i+1)%64 == 0 then
            digits := data :: digits
            data := 0
        if panels.size%64 != 0 then digits := data :: digits
        out := digits.reverse :: out
      return (sorted.size,out.reverse)
    return grouped.toList.map pack

end ConductorDescent.Nineteen.Low.Check
