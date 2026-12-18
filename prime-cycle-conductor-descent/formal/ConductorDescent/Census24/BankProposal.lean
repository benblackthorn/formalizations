module

public import ConductorDescent.Census24.WindowExclusion

/-!
# Proposing the bit columns of one window

Compute the ordering key by multiplying the two base-256 cyclic
evaluations. Add 64 in each place before subtracting, leaving the
three low bits unchanged. The comparison proof checks the proposed
rows directly using the multiplicities.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

namespace Windows

/-- Propose a bank for the given coordinates and parent nodes.
The lengths in the input are checked separately. -/
@[expose]
def proposal (r : ℕ) (points : List (ℕ × ℕ)) (ps : Batch) : Bank := Id.run do
  let s := 2*r
  let modulus := 2^(40*s)-1
  let weight := fun j d => 2^(8*((5*j+s*d)%(5*s)))
  let mut goal := 64*(modulus/255)
  for t in [:24] do
    for d in [:5] do
      let q := if t == 0 then (if d == 0 then 48 else 0) else (if d == 0 then 8 else 10)
      goal := goal + q * weight (24-t) d
  let mut shifts := #[]
  for (t,d) in points do shifts := shifts.push (8*((5*(s-t)+s*d)%(5*s)))
  let colors := fun a => (a &&& 1) ||| ((a &&& 2) <<< 11) ||| ((a &&& 4) <<< 22)
  let mut pool := #[]
  for a in [:5] do
    let x := 1 <<< (4*a)
    let y := 1 <<< (2*a)
    if r == 6 then
      for b in [a:5] do
        pool := pool.push (x+(1 <<< (4*b)),y+(1 <<< (2*b)),colors a+(colors b <<< 6))
    else pool := pool.push (x,y,colors a)
  let mut rows := #[]
  for (_,p) in ps do
    let mut group := #[]
    for (a,e) in [(p.1,0),(p.2,1)] do
      -- Accumulate both cyclic evaluations, the half code and the token bits.
      let mut entries := #[(0,0,0,0)]
      let mut total := 0
      for j in [:r] do
        let v := (a >>> (20*j)) &&& 0xFFFFF
        for d in [:5] do total := total + (((v >>> (4*d)) &&& 15) <<< (10*j+2*d))
        let mut next := #[]
        for (x,y,z) in pool do
          if (v+0x88888-x) &&& 0x88888 != 0x88888 then continue
          let mut first := 0
          let mut second := 0
          for (t,c) in [(j,x),(j+r,v-x)] do
            for d in [:5] do
              let n := (c >>> (4*d)) &&& 15
              first := first + n * weight t d
              second := second + n * weight (s-t) (5-d)
          let rank := y <<< (10*j)
          let bits := z <<< j
          for (f,g,k,u) in entries do
            if j+1 == r && 2*(k+rank) ≥ total then continue
            next := next.push (f+first,g+second,k+rank,u+bits)
        entries := next
      for (f,g,k,u) in entries do
        let x := f*g % modulus
        let v := if e == 0 then x else goal-x
        let mut key := 0
        for j in [:shifts.size] do
          key := key + (((v >>> shifts.getD j 0) &&& 7) <<< (3*j))
        let order := (((key <<< 1) + e) <<< (10*r)) + k
        group := group.push ((order <<< 37) + (e <<< 36) + u)
    rows := rows ++ group.qsort
  -- Transpose each square of 64 rows by exchanging the six index bits.
  let square := 2^4096-1
  let mut swaps := #[]
  for k in [1,2,4,8,16,32] do
    let mask := (square / (2^(64*k)+1)) &&& ((square / (2^k+1)) <<< k)
    swaps := swaps.push (63*k,mask)
  let rowMask := 2^37-1
  let mut panels := #[]
  for j in [:(rows.size+63)/64] do
    let mut x := 0
    for i in [:64] do
      x := x ||| ((rows.getD (64*j+i) 0 &&& rowMask) <<< (64*i))
    for (k,m) in swaps do
      let change := (x ^^^ (x >>> k)) &&& m
      x := x ^^^ change ^^^ (change <<< k)
    panels := panels.push x
  let mut out := []
  let strip := 2^64-1
  for j in [:37] do
    let mut data := 0
    let mut digits := []
    for i in [:panels.size] do
      let x := (panels.getD i 0 >>> (64*j)) &&& strip
      data := data ||| (x <<< (64*(i%128)))
      if (i+1)%128 == 0 then
        digits := data :: digits
        data := 0
    if panels.size%128 != 0 then digits := data :: digits
    out := digits.reverse :: out
  return out.reverse

end Windows

end ConductorDescent.Census24
