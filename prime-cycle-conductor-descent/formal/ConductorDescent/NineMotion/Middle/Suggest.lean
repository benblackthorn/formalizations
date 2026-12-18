module

public import ConductorDescent.NineMotion.Middle.Fans
public import ConductorDescent.NineMotion.Middle.Menu
import Mathlib.Util.TermReduce

/-!
# Finding an interval partition

Try both ends of the next coordinate and then bisect. A failed
interval carries one row of nonnegative multipliers and a signed
constant. Sort the upper endpoints for the covering argument.
An interval reaching a single unresolved point is recorded with
its position, key and endpoint.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Search

/-- Number of records, five columns and the proposed exceptional points. -/
abbrev Packet := Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat × Nat)

/-- Propose interval bounds and isolated exceptions for a consecutive range of skew keys. -/
@[expose] def propose (keys : Nat) (bank : Array Fan)
    (start length : Nat) : Packet := Id.run do
  let q := (delta% kernelCoefficients).toArray
  let mut result := Array.replicate 5 0
  let mut buffer := Array.replicate 5 0
  let mut exceptions := []
  let mut count := 0
  let mut low := 0
  let mut past := 0
  let segment := (keys >>> (28*start)) &&& ((1 <<< (28*length))-1)
  for r in [:length] do
    let t := (segment >>> (28*r)) &&& (2^28-1)
    let mut k := #[]
    let mut fees := #[]
    for i in [:14] do
      k := k.push ((((t >>> (2*((i+13)%14))) &&& 3 : Nat) : Int) - 1)
    for j in [:14] do
      let mut h := 0
      for i in [:14] do
        let a := (j+1)*(i+1)%29
        h := h + k.getD i 0*(q.getD a 0-q.getD (29-a) 0)
      fees := fees.push h.natAbs
    let mut hits := #[]
    let mut next := #[0]
    for i in [:14] do
      if next.isEmpty then break
      let (lanes,b,costs,terms,neg,pos,tip) := bank.getD i (0,0,#[],#[],0,0,0)
      let mut fixed := b
      for j in [:14] do fixed := fixed + ((fees.getD j 0*costs.getD j 0 : Nat) : Int)
      for j in [:i] do fixed := fixed + terms.getD j 0*(k.getD j 0).natAbs
      fixed := fixed + (neg+pos)*(k.getD i 0).natAbs
      let width := (13-i)*3
      let tail := (1 <<< width)-1
      let stock := next
      next := #[]
      for headDigits in stock do
        let mut bill := fixed
        for j in [:i] do
          let d := (headDigits >>> (3*(i-j-1))) &&& 7
          bill := bill + terms.getD j 0*(2*d : Nat)
        let test := fun a u : Nat => Id.run do
          let mask := (bill + neg*(2*a : Nat) + pos*(2*u : Nat)).toNat &&& lanes
          if mask == 0 then return 0
          return (tip >>> (152*(mask.log2/40))) &&& (2^152-1)
        let endAt := fun j : Nat => ((8*headDigits+j) <<< width) ||| tail
        let stop := test 0 7
        if stop != 0 then
          hits := hits.push (endAt 7,stop)
          continue
        let mut a := 0
        let mut b := 7
        let mut cert := 0
        for _ in [:3] do
          let x := (a+b)/2
          let c := test 0 x
          if c == 0 then b := x
          else
            a := x+1
            cert := c
        if a != 0 then hits := hits.push (endAt (a-1),cert)
        let left := a
        a := 0
        b := 7
        for _ in [:3] do
          let x := (a+b+1)/2
          let c := test x 7
          if c == 0 then a := x
          else
            b := x-1
            cert := c
        if b != 7 then hits := hits.push (endAt 7,cert)
        for x in [left:b+1] do
          if i == 13 then hits := hits.push (endAt x,test x x)
          else next := next.push (8*headDigits+x)
    for (u,c) in hits.qsort (fun a b => a.1 < b.1) do
      if c == 0 then exceptions := (count,t,u) :: exceptions
      let key := t ||| (((c >>> 108) &&& (2^18-1)) <<< 28)
      let last := ((c >>> 90) &&& (2^18-1)) ||| ((c >>> 126) <<< 18)
      let data := #[key,u,c &&& (2^45-1),(c >>> 45) &&& (2^45-1),last]
      for i in [:5] do buffer := buffer.modify i (· ||| (data.getD i 0 <<< low))
      count := count+1
      low := low+48
      if low == 12288 then
        for i in [:5] do result := result.modify i (· ||| (buffer.getD i 0 <<< past))
        buffer := Array.replicate 5 0
        past := past+low
        low := 0
  for i in [:5] do result := result.modify i (· ||| (buffer.getD i 0 <<< past))
  return (count,result.getD 0 0,result.getD 1 0,result.getD 2 0,result.getD 3 0,
    result.getD 4 0,exceptions.reverse)

end ConductorDescent.NineMotion.Middle.Search
