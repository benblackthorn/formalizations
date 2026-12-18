module

public import ConductorDescent.Census24.Estimates
public import ConductorDescent.Census24.RootProposal

/-!
# Proposing representatives at the first comparison

Order the columns from left to right. For each common choice of
direction and alphabet scale, take the least shift and adjoint
on each row separately, then put the smaller row first. The
resulting motions and fibre estimates must be checked separately.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Group → Rectangle

/-- Propose the representatives, bounds and motion codes.
Indices and bounds here are suggestions for the later checks. -/
def motionProposal (ps : List Page) (g : List Rectangle) :
    List Estimate × Packets := Id.run do
  let rowMask := 2^60-1
  let mut rows := #[]
  for (count,chunks) in ps do
    let mut code := 0
    for x in chunks.reverse do code := x + (code <<< 4096)
    for j in [:count] do rows := rows.push ((code >>> (180*j)) &&& rowMask)
  let least := fun (p m c : ℕ) => Id.run do
    let mut best := (2^60,0)
    for e in [:2] do
      let a := if e == 0 then c else 5-c
      let sign := if e == m then 1 else 2
      let mut cols := #[]
      for j in [:3] do
        let x := (p >>> (20*j)) &&& 0xFFFFF
        let mut y := 0
        for d in [:5] do
          y := y + (((x >>> (4*((d*a)%5))) &&& 15) <<< (4*d))
        cols := cols.push y
      for u in [:3] do
        let mut t := 0
        for j in [:3] do t := (t <<< 20) + cols.getD ((sign*j+u)%3) 0
        if t < best.1 then best := (t,3*e+u)
    return best
  let mut assigned := #[]
  let mut ids := #[]
  for (left,right) in g do
    let mut block := #[]
    for i in left do
      for j in right do
        let mut best := (2^120,0)
        for c in [1:5] do
          for m in [:2] do
            let (x,u) := least (rows.getD i 0) m c
            let (y,v) := least (rows.getD j 0) m c
            let z := (min x y <<< 60) + max x y
            let e := if x > y then 1 else 0
            if z < best.1 then best := (z,144*(c-1)+72*m+36*e+6*u+v)
        block := block.push best
        ids := ids.push best.1
    assigned := assigned.push block
  let reverse := fun x =>
    ((x &&& 0xFFFFF) <<< 40) + (x &&& 0xFFFFF00000) + ((x >>> 40) &&& 0xFFFFF)
  let mut catalogue := #[]
  let mut reps := #[]
  for z in ids.qsort do
    if catalogue.back? == some z then continue
    let cap := match catalogue.size with
      | 68 => 512
      | 72 => 1536
      | 73 => 28672
      | _ => 0
    catalogue := catalogue.push z
    reps := reps.push ((reverse (z >>> 60),reverse z),cap)
  let mut motions := #[]
  for i in [:(assigned.size+7)/8] do
    let mut codes := #[]
    for j in [:8] do
      for (z,c) in assigned.getD (8*i+j) #[] do
        codes := codes.push (c + 1024 * catalogue.idxOf z)
    let mut packed := 0
    for c in codes do packed := (packed <<< 32)+c
    motions := motions.push (codes.size-1,packed)
  return (reps.toList,motions.toList)

/-- One code per matched pair, in blocks of eight rectangles. -/
@[expose]
def reductionData : List Estimate × Packets :=
  eval% ((delta% motionProposal) (delta% initialPages)
    ((delta% initialProposal) (delta% propose) (delta% initialPages)).2)

end ConductorDescent.Census24
