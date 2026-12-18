module

public import ConductorDescent.Applications.SignReduce

/-!
# Selecting a few useful equations

For each system greedily choose the next reduced row that
leaves the fewest surviving assignments. Systems still admitting
an assignment are passed to a separate test.
-/

public section

namespace ConductorDescent.SignSearch

/-- Row count minus one, shared count, exceptions, flags and weights. -/
abbrev Block := Nat × Nat × List Nat × List Nat × List (List Nat)

/-- Choose weights for R equations on d shared positions, with R positive. -/
@[expose]
def pick (q R d : Nat) (M : Reduction) : Block := Id.run do
  -- Packed field operations on the three bit planes.
  let bits := fun j => 2 ^ j - 1
  let choose := fun (t x y : Nat) => y ^^^ (t &&& (x ^^^ y))
  let zero := ((0, 0, 0) : Nat × Nat × Nat)
  let select := fun t (x y : Nat × Nat × Nat) =>
    (choose t x.1 y.1, choose t x.2.1 y.2.1, choose t x.2.2 y.2.2)
  let diff := fun (x y : Nat × Nat × Nat) =>
    let b := x.1 &&& y.1
    let d := x.2.1 ^^^ y.2.1
    let e := x.2.2 ^^^ y.2.2
    let z := (x.1 ^^^ y.1) ||| (b &&& (d ||| e))
    let m := choose b (choose d e (x.1 ^^^ x.2.1)) (choose x.1 x.2.1 y.2.1)
    let h := choose (x.2.1 &&& d) y.2.2 (x.2.2 ^^^ y.2.1)
    (z, m, choose b h (choose x.1 x.2.2 (y.1 ^^^ y.2.2)))
  let plus := fun x (y : Nat × Nat × Nat) => diff x (y.1, y.2.1, y.1 ^^^ y.2.2)
  let low := bits q
  let get := fun j (x : (Nat × Nat × Nat)) =>
    (x.1 >>> (j*q) &&& low, x.2.1 >>> (j*q) &&& low, x.2.2 >>> (j*q) &&& low)
  let tile := fun n x => Id.run do
    let mut y := x
    for j in [:n] do y := y ||| (y <<< (q*2^j))
    return y
  let mut counts := Array.replicate (d+1) 0
  counts := counts.setIfInBounds 0 low
  let mut overflow := 0
  let mut slots := #[]
  for i in [:58] do
    let f := M.2.2.getD i 0
    let mut active := 0
    let mut sites := #[]
    for j in [:d+1] do
      let old := counts.getD j 0
      sites := sites.push (old &&& f)
      if j == d then overflow := overflow ||| (old &&& f)
      counts := counts.setIfInBounds j (choose f active old)
      active := old
    slots := slots.push sites
  let mut possible := #[]
  let mut L := #[]
  let area := bits (30*q)
  let full := bits (q*2^d)
  for i in [:30] do
    let v := M.1.getD i zero
    let mut sum := get 58 v
    for j in [:d] do
      let mut c := zero
      for h in [:58] do
        let use := (slots.getD h #[]).getD j 0
        if use != 0 then c := select use (get h v) c
      let x := (tile j c.1, tile j c.2.1, tile j c.2.2)
      let s := plus sum x
      let t := diff sum x
      let add := fun a b => a ||| (b <<< (q*2^j))
      sum := (add s.1 t.1, add s.2.1 t.2.1, add s.2.2 t.2.2)
    let present := tile d (M.2.1.getD i 0)
    let allowed := choose present (sum.1 &&& (sum.2.1 ^^^ full)) (sum.1 ^^^ full)
    possible := possible.push allowed
    let getL := fun x => x >>> (q*59) &&& area
    L := L.push (getL v.1, getL v.2.1, getL v.2.2)
  -- Add the interleaved binary populations in a balanced tree.
  let sizes := fun x => Id.run do
    let mut c := #[x]
    for t in [:d] do
      let shift := q*2^(d-1-t)
      let cut := bits shift
      let mut carry := 0
      let mut next := #[]
      for y in c do
        let a := y &&& cut
        let b := y >>> shift
        let h := a ^^^ b
        next := next.push (h ^^^ carry)
        carry := (h &&& carry) ||| (a &&& b)
      c := next.push carry
    return c
  let mut alive := full
  let mut weights := Array.replicate 90 0
  for r in [:R] do
    let mut best := Array.replicate (d+1) low
    let mut after := alive
    let mut out := zero
    for i in [:30] do
      let pass := alive &&& possible.getD i 0
      let cost := sizes pass
      let mut less := 0
      for j in [:d+1] do
        let b := best.getD j 0
        less := choose (b ^^^ cost.getD j 0) b less
      if less == 0 then continue
      for j in [:d+1] do
        best := best.setIfInBounds j (choose less (cost.getD j 0) (best.getD j 0))
      after := choose (tile d less) pass after
      out := select (tile 5 less &&& area) (L.getD i zero) out
    alive := after
    for j in [:30] do
      let y := get j out
      let values := #[y.1, y.2.1, y.2.2]
      for t in [:3] do
        let k := j + t*30
        let z := values.getD t 0 <<< (q*r)
        weights := weights.setIfInBounds k (weights.getD k 0 ||| z)
  let mut deferred := overflow
  for x in sizes alive do deferred := deferred ||| x
  let mut ids := []
  for i in [:q] do
    if deferred.testBit i then ids := i :: ids
  let mut packed := []
  for x in weights do
    let mut word := []
    for j in [:(q*R+4095)/4096] do
      word := (x >>> (4096*j) &&& bits 4096) :: word
    packed := word.reverse :: packed
  return (R-1, d, ids.reverse, M.2.2.toList, packed.reverse)

end ConductorDescent.SignSearch
