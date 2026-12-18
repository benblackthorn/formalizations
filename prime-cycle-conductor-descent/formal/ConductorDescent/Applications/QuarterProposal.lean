module

public import ConductorDescent.Applications.QuarterAudit
public import ConductorDescent.Census24.PositiveProposal

/-!
# A proposed partition of each real comparison

Apply the positivity tests and sort the resulting mask pairs by
score. Only a block of equal scores containing both sides needs
to be marked. For these blocks calculate the skew scores as well.

The disjoint intervals supply distinct admissible records.
By `Paid.boundary` there are at most `price ds` such records.
When the count reaches this bound, `finish` proves completeness.
The intervals need not cover the whole range of scores.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- No entries, reports or requests. -/
@[expose]
def emptyBank : Bank := ([],[],[],[])

/-- Propose the receipts and the sequence of sorted windows. -/
@[expose]
def proposal (choose : List ℕ → List (ℕ × ℕ) → ℕ → ℕ × ℕ)
    (g : Group) (ps : List (ℕ × ℕ × ℕ)) (us : List ℕ) (ds : List (ℕ × ℕ))
    (ms : List ℕ) (rows hits : ℕ) : Book × List Bank := Id.run do
  let evenWeight := delta% evenWeight
  let oddWeight := delta% oddWeight
  let target := (50*evenWeight 0)%2^40
  let counter := fun (k r : ℕ) => (2^40+k-r)%2^40
  let code := fun (i a b : ℕ) => i*262144+a*512+b
  let source := fun (r : ℕ) => (g.1 ++ g.2).getD (r/262144) 0
  let pivot := g.1.length*262144
  let cell := fun (x i : ℕ) => (x >>> (3*i)) % 8
  let letters (x j : ℕ) : List ℕ :=
    let ds := List.range 25
    let order := match ds.find? (fun d => cell x (25*j+d) == 1) with
      | some d => d :: ds.erase d
      | none => ds
    order.flatMap fun d => List.replicate (cell x (25*j+d)) d
  let checks := fun (x : ℕ) =>
    let n := fun i => cell x i + cell x (25+i)
    let a := n 1
    let b := n 2
    let c := n 3
    let d := n 4
    (a+d,b+c,(a+b)*c+b*d != 0,(a+c)*d+a*b != 0)
  let passes := fun x y =>
    let (a,b,c,d) := checks x
    let (u,v,w,z) := checks y
    a+u != 1 && b+v != 1 && (c || w) && (d || z)
  let unpack (p : ℕ × ℕ × ℕ) := p.1 + (p.2.1 <<< 7392) + (p.2.2 <<< 14784)
  let outline (l : List ℕ) := Id.run do
    let zs := (ps.map unpack).toArray
    let u := ((1 <<< (462*48))-1)/(2^48-1)
    let mut t := 12 * evenWeight 0 * u
    for i in [:12] do
      for j in [:i] do
        let w := evenWeight ((l.getD i 0 + 25 - l.getD j 0)%25)
        let d := zs.getD i 0 ^^^ zs.getD j 0
        t := t + 2 * (w * (u ^^^ d) + (2^40-w)*d)
    return (List.range 462).toArray.map fun i => (t >>> (i*48)) % 2^40
  let suggestion (r : ℕ) : ℕ := Id.run do
    let x := source r
    let a := ms.getD (r/512%512) 0
    let b := ms.getD (r%512) 0
    let mut z := 0
    let mut i := 0
    for u in letters x 0 do
      let mut j := 0
      for v in letters x 1 do
        let w := oddWeight ((u+25-v)%25)
        z := z + (if a.testBit i == b.testBit j then w else 2^40-w)
        j := j+1
      i := i+1
    return (2*z)%2^40
  let words (xs : Array ℕ) : List ℕ := Id.run do
    let mut out := #[]
    let mut t := 0
    let mut n := 0
    for x in xs do
      t := t + (x <<< (26*n))
      n := n+1
      if n == 256 then
        out := out.push t
        t := 0
        n := 0
    if n != 0 then out := out.push t
    return out.toList
  let proposed (xs : Array ℕ) : Bank := Id.run do
    let mut left := #[]
    let mut right := #[]
    let mut calls := #[]
    for x in xs do
      if x%67108864 ≥ 33554432 then
        let r := x % 33554432
        let d := (r,x/67108864,suggestion r)
        if r < pivot then left := left.push d else right := right.push d
    for x in left do
      for y in right do
        if x.2.1 == y.2.1 && passes (source x.1) (source y.1) then
          if x.2.2 == counter 0 y.2.2 then calls := calls.push (x.1,y.1,false)
          if x.2.2 == y.2.2 then calls := calls.push (x.1,y.1,true)
    return (words (xs.map (·%67108864)),left.toList,right.toList,calls.toList)
  let candidates := Id.run do
    let mut counts := #[]
    let mut entries := #[]
    let mut i := 0
    for x in g.1 ++ g.2 do
      let (dense,n) := choose us ds x
      let cs := (List.range 27).map fun j => (dense >>> (8192*j)) % 2^8192
      counts := counts.push (cs,n)
      let u := outline (letters x 0)
      let v := outline (letters x 1)
      let mut j := 0
      for c in cs do
        let mut w := c
        for _ in [:8192] do
          if w == 0 then break
          let bit := w.log2
          let addr := 8192*j+bit
          let a := addr%462
          let b := addr%463
          let r := (u.getD a 0 + v.getD b 0)%2^40
          let k := if i < g.1.length then r else counter target r
          entries := entries.push (k*33554432 + code i a b)
          w := w - (1 <<< bit)
        j := j+1
      i := i+1
    return (counts.toList, entries.qsort (· < ·))
  let (book,es) := candidates
  let mut out := #[]
  let mut window := #[]
  let mut next := 0
  let mut count := 0
  for i in [:es.size] do
    if i < next then continue
    let x := es.getD i 0
    let key := x / 33554432
    next := i+1
    for j in [i+1:es.size] do
      if es.getD j 0 / 33554432 != key then break
      next := j+1
    let both := x%33554432 < pivot && es.getD (next-1) 0 % 33554432 ≥ pivot
    let n := if both then next-i else 0
    if !window.isEmpty && (window.size+(next-i) > rows || count+n > hits) then
      out := out.push (proposed window)
      window := #[]
      count := 0
    count := count+n
    let tag := key * 67108864 + if both then 33554432 else 0
    for j in [i:next] do
      window := window.push (tag + es.getD j 0 % 33554432)
  out := out.push (proposed window)
  return (book,out.toList)

/-- Read the proposed bank for a window. -/
@[expose]
def bank (z : Book × List Bank) (i : ℕ) := z.2.getD i emptyBank

end ConductorDescent.Pentagon.Quarter
