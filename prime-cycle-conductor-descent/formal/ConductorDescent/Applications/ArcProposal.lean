module

public import ConductorDescent.Applications.ColumnBank

/-!
# Suggesting parity windows

Compare the seventy pentagon inventories up to rotation.
Use partial column sums to propose the minimum of each orbit.
The most significant digit of the smaller signed key is at
most eight. The proposal is evaluated to obtain witnesses.
Their validity and coverage are checked independently.
-/

public section

namespace ConductorDescent.Pentagon.Parity

/-- Interval endpoints, width, mass, transposed fields, reports and positions. -/
abbrev Record := Nat × Nat × Nat × Nat × List (List Nat) × List Nat × List Nat

/-- Read the transposed code columns of one window. -/
@[expose]
def raw (z : Record) := ColumnBank.column z.2.2.2.2.1

/-- Sort the keys and propose cuts by record count and number of matches. -/
@[expose]
def proposal (stop high : Nat) : List Record := Id.run do
  -- Use five places per comparison digit to leave room for subtraction.
  let mask := 2^200-1
  let lane := (2^50-1)/31
  let guardBit := 16*lane
  let field := 15*lane
  let negbase := 16*((2^60-1)/31)
  let negmask := 15*((2^60-1)/31)
  let turn := fun x : Nat =>
    ((x >>> 5) &&& (2^45-1)) ||| ((x &&& 31) <<< 45) |||
    ((x >>> 5) &&& (31 <<< 50)) ||| ((x &&& (31 <<< 50)) <<< 5)
  -- The leading pair of residues restricts the shift parity and the sign.
  let mut gates : Array (List (Nat × Bool)) := #[]
  for pair in [:256] do
    let x := pair%16
    let y := pair/16
    let u := (16-x)%16
    let v := (16-y)%16
    let t := min (min (x+16*y) (y+16*x)) (min (u+16*v) (v+16*u))
    let mut tests := []
    if t == x+16*y then tests := (0,false) :: tests
    if t == y+16*x then tests := (1,false) :: tests
    if t == u+16*v then tests := (0,true) :: tests
    if t == v+16*u then tests := (1,true) :: tests
    gates := gates.push tests
  let low := 2^75-1
  -- Pack the twenty possible rotations in successive 75-bit fields.
  let mut slots := #[]
  for j in [:25] do
    let mut packet := 0
    let mut i := j
    for b in [:20] do
      packet := packet ||| (1 <<< (75*b+3*i))
      i := (13*i)%25
    slots := slots.push packet
  let mut stock := #[]
  for a in [:5] do
    for b in [a:5] do
      for c in [b:5] do
        for d in [c:5] do
          stock := stock.push [0,a,b,c,d]
  let mut out := #[]
  for tags in stock do
    let count := fun d : Nat => tags.count (d%5) - if d == 0 then 1 else 0
    -- Take the least inventory under multiplication by two.
    let stockAt := fun a =>
      count (a%5) + 8*count ((2*a)%5) + 64*count ((3*a)%5) + 512*count ((4*a)%5)
    if (List.range 3).any (fun i => decide (stockAt (i+2) < stockAt 1)) then continue
    let mut pivot := 0
    let mut floor := 6
    for j in [1:5] do
      if count j != 0 && count j < floor then
        floor := count j
        pivot := j
    let mut full := 0
    let mut edge := 0
    for i in [:25] do
      full := full + count i * slots.getD i 0
      if i%5 == pivot then edge := edge + (count i <<< (3*i))
    -- Enumerate partial columns at every possible size.
    let generate := fun (js : List Nat) => Id.run do
      let mut work := Array.replicate 13 (#[] : Array (Nat × Nat × Nat))
      work := work.setIfInBounds 0 #[(0,0,0)]
      for i in js do
        let cap := count i
        if cap == 0 then continue
        let mut z := Array.replicate 13 (#[] : Array (Nat × Nat × Nat))
        for n in [:13] do
          let mut next := #[]
          for j in [:min n cap+1] do
            let d := j <<< (8*i)
            let e := j <<< (8*((25-i)%25))
            let a := j * slots.getD i 0
            for (u,v,p) in work.getD (n-j) #[] do
              next := next.push (u+d,v+e,p+a)
          z := z.setIfInBounds n next
        work := z
      return work
    -- Compare one pentagon with its rotations and their complements first.
    let ps := generate ((List.range 25).filter fun j => j%5 == pivot)
    let lo := generate ((List.range 13).filter fun j => j%5 != pivot)
    let hi := generate ((List.range' 13 12).filter fun j => j%5 != pivot)
    for n in [:13] do
      for (a,b,c) in ps.getD n #[] do
        let top := c &&& low
        if [0,4,8,12,16].any (fun j =>
            let u := (c >>> (j*75)) &&& low
            top < u || top < edge-u) then continue
        for m in [:13-n] do
          let small := lo.getD m #[]
          for (d,f,g) in hi.getD (12-n-m) #[] do
            for (u,v,p) in small do
              let e := a+d+u
              let a := b+f+v
              -- Fold a circular product in base 256.
              let t := e*a
              let r := 2*((t &&& mask)+(t >>> 200)) + e+a-12
              let entries := (((r >>> 8) &&& 15) <<< 0) |||
                (((r >>> 16) &&& 15) <<< 5) |||
                (((r >>> 32) &&& 15) <<< 10) |||
                (((r >>> 64) &&& 15) <<< 15) |||
                (((r >>> 72) &&& 15) <<< 20) |||
                (((r >>> 56) &&& 15) <<< 25) |||
                (((r >>> 88) &&& 15) <<< 30) |||
                (((r >>> 24) &&& 15) <<< 35) |||
                (((r >>> 48) &&& 15) <<< 40) |||
                (((r >>> 96) &&& 15) <<< 45)
              let after := (entries >>> 10) ||| ((entries &&& 1023) <<< 40)
              let origin := r &&& 15
              let x := (16+((r >>> 40) &&& 15)-origin) &&& 15
              let y := (16+((r >>> 80) &&& 15)-origin) &&& 15
              let h := ((guardBit+entries-after) &&& field) ||| (x <<< 50) ||| (y <<< 55)
              let minus := (negbase-h) &&& negmask
              let mut key := 2^60
              let mut starts := []
              for (offset,reverse) in gates.getD (x+16*y) [] do
                if reverse && h == minus then continue
                let v := if reverse then minus else h
                let mut k := if offset == 0 then v else turn v
                let cap := k &&& (1023 <<< 50)
                for j in [:5] do
                  if k ≤ key then
                    if k < key then starts := []
                    key := k
                    starts := (offset+2*j,reverse) :: starts
                  k := cap ||| ((k >>> 10) &&& (2^40-1)) ||| ((k &&& 1023) <<< 40)
              let packet := c+g+p
              let other := full-packet
              let w := 10/starts.length
              for (a,reverse) in starts do
                let get := fun (j : Nat) =>
                  let x := (packet >>> (75*j)) &&& low
                  let y := (other >>> (75*j)) &&& low
                  max x y + (min x y <<< 75)
                let left := get a
                let right := get (a+10)
                let code := min left right
                let tag := 2*key+reverse.toNat
                let sides := if left == right then 1 else 2
                let flags := 2*(sides*w) + if h == minus then 1 else 0
                out := out.push ((((tag <<< 150)+code) <<< 6)+flags)
  -- Transpose sixty-four rows per block, then split the columns into limbs.
  let transpose := fun (rows : Array Nat) (n : Nat) => Id.run do
    let square := 2^4096-1
    let strip := 2^64-1
    let mut swaps := #[]
    for s in [1,2,4,8,16,32] do
      let mask := (square/(2^(64*s)+1)) &&& ((square/(2^s+1)) <<< s)
      swaps := swaps.push (63*s,mask)
    let mut out := []
    for block in [:(n+63)/64] do
      let mut panels := #[]
      for j in [:(rows.size+63)/64] do
        let mut x := 0
        for i in [:64] do
          let a := (rows.getD (64*j+i) 0 >>> (64*block)) &&& strip
          x := x ||| (a <<< (64*i))
        for (s,m) in swaps do
          let change := (x ^^^ (x >>> s)) &&& m
          x := x ^^^ change ^^^ (change <<< s)
        panels := panels.push x
      for j in [:min 64 (n-64*block)] do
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
    return out.reverse
  let layout := 2^150-1
  -- Remove duplicates left by symmetric inventories.
  let mut order := #[]
  let mut seen := 0
  for word in out.qsort do
    if word != seen then order := order.push word
    seen := word
  let mut banks := []
  let mut boundary := 0
  let mut start := 0
  let mut mass := 0
  let mut rows := #[]
  let mut reports := []
  let mut positions := []
  let mut hits := 0
  for i in [:order.size] do
    if i < start+rows.size then continue
    let first := order.getD i 0
    let key := first >>> 157
    let mut j := i+1
    for l in [i+1:order.size] do
      if order.getD l 0 >>> 157 != key then break
      j := l+1
    let last := order.getD (j-1) 0
    let keep := first.testBit 0 || (first ^^^ last).testBit 156
    if !rows.isEmpty && (j-start > stop || (keep && hits+j-i > high)) then
      let mut top := 0
      for l in [:12] do
        top := top ||| (((key >>> (5*l)) &&& 15) <<< (4*l))
      let bank := (boundary,top,rows.size,mass,transpose rows 150,reports.reverse,positions.reverse)
      banks := bank :: banks
      boundary := top
      start := i
      mass := 0
      hits := 0
      rows := #[]
      reports := []
      positions := []
    for l in [i:j] do
      let word := order.getD l 0
      let code := (word >>> 6) &&& layout
      rows := rows.push code
      mass := mass + (word &&& 62)
      if keep then
        reports := code :: reports
        positions := (l-start) :: positions
        hits := hits+1
  let tail := (boundary,9*2^44,rows.size,mass,transpose rows 150,reports.reverse,positions.reverse)
  return (tail :: banks).reverse

end ConductorDescent.Pentagon.Parity
