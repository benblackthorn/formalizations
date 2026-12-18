module

public import ConductorDescent.Census24.Slices

/-!
# Organising the matched children of one level

Keep the active nodes in a short list. Pack the remaining parents
into windows by the number of rows needed to check them. The
references let the scalar comparisons verify the classification
without making any assumptions about this generator.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- Obtain the scalar reports in one interval of parents. -/
@[expose]
def groupProposal (f : ℕ → ℕ → ℕ → Report) (r : ℕ) (es : List Estimate) (i n : ℕ) :=
  ((es.drop i).take n).map fun e => f r e.1.1 e.1.2

/-- Propose active rows, empty windows and the child references.
The marks are sorted positions with suggested fibre bounds. -/
@[expose]
def layerProposal (f : ℕ → ℕ → ℕ → Report) (r : ℕ) (es : List Estimate)
    (marks : List (ℕ × ℕ)) : Layer := Id.run do
  let pool := fun h => Id.run do
    let mut cols := #[]
    for u in [:h+1] do
      for v in [:h-u+1] do
        for w in [:h-u-v+1] do
          for x in [:h-u-v-w+1] do
            cols := cols.push (u + 16 * (v + 16 * (w + 16 * (x + 16 * (h-u-v-w-x)))))
    return cols
  let half := pool (12/r)
  let make := fun (a : ℕ) => Id.run do
    let get := fun j => (a >>> (20*j)) &&& 0xFFFFF
    let mut cut := 0
    for j in [:r] do
      if get j &&& 0x11111 != 0 then cut := j
    let mut rows := #[]
    for j in [:r] do
      let v := get j
      let mut row := #[]
      for c in half do
        if (v+0x88888-c) &&& 0x88888 != 0x88888 then continue
        if j == cut && 2*c > v then continue
        row := row.push ((c + ((v-c) <<< (20*r))) <<< (20*j))
      rows := rows.push row
    return fun t => Id.run do
      let mut k := t
      let mut value := 0
      for row in rows do
        value := value + row.getD (k%row.size) 0
        k := k/row.size
      return value
  -- Retain the original position of each child during the sorting step.
  let mut children := #[]
  let mut counts := #[]
  for ((x,y),_) in es do
    let g := (f r x y).2
    let a := make x
    let b := make y
    let start := children.size
    for (left,right) in g do
      for i in left do
        for j in right do
          let code := (a i <<< (40*r)) + b j
          children := children.push ((code <<< 16) + children.size)
    counts := counts.push (children.size-start)
  let s := 2*r
  let quarters := pool (12/s)
  let width := fun (x : ℕ) => Id.run do
    let mut n := 1
    for j in [:s] do
      let v := (x >>> (20*j)) &&& 0xFFFFF
      let mut k := 0
      for c in quarters do
        if (v+0x88888-c) &&& 0x88888 == 0x88888 then k := k+1
      n := n*k
    return n
  let cap := if s == 6 then 262144 else 131072
  let limit := if s == 6 then 62 else 92
  let active := marks.toArray
  let mut ix := Array.replicate children.size 0
  let mut selected := #[]
  let mut windows := #[]
  let mut current := #[]
  let mut used := 0
  let mut rank := 0
  let mask := 2^(40*r)-1
  for c in children.qsort do
    let addr := c%65536
    let x := c >>> (40*r+16)
    let y := (c >>> 16) &&& mask
    let (next,bound) := active.getD selected.size (children.size,0)
    if rank == next then
      ix := ix.setIfInBounds addr selected.size
      selected := selected.push ((x,y),bound)
    else
      let k := (width x + width y)/2
      if used+k > cap || current.size == limit then
        windows := windows.push current.toList
        current := #[]
        used := 0
      ix := ix.setIfInBounds addr (256*(windows.size+1)+current.size)
      current := current.push (k,x,y)
      used := used+k
    rank := rank+1
  if !current.isEmpty then windows := windows.push current.toList
  let mut routes := #[]
  let mut pos := 0
  for n in counts do
    let mut route := 0
    for j in [:n] do
      route := route + (ix.getD pos 0 <<< (16*j))
      pos := pos+1
    routes := routes.push route
  return (selected.toList,windows.toList,routes.toList)

end ConductorDescent.Census24
