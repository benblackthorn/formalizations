module

/-!
# Proposing equations on the two sign blocks

Simultaneous row reduction records one mask of free positions
and the coefficients of the row operations. These suggestions
are independent of the proof of exclusion.
-/

public section

namespace ConductorDescent.SignSearch

/-- Reduced equations, pivot flags and shared positions. -/
abbrev Reduction := Array (Nat × Nat × Nat) × Array Nat × Array Nat

/-- Reduce the twenty-eight lag rows and two mass rows. -/
@[expose]
def reduce (q : Nat) (A X Z : Array Nat) : Reduction := Id.run do
  -- Packed field operations on the three bit planes.
  let bits := fun j => 2 ^ j - 1
  let choose := fun (t x y : Nat) => y ^^^ (t &&& (x ^^^ y))
  let zero := ((0, 0, 0) : Nat × Nat × Nat)
  let select := fun t (x y : Nat × Nat × Nat) =>
    (choose t x.1 y.1, choose t x.2.1 y.2.1, choose t x.2.2 y.2.2)
  let prod := fun (x y : Nat × Nat × Nat) =>
    (x.1 &&& y.1, x.2.1 ^^^ y.2.1, x.2.2 ^^^ y.2.2 ^^^ (x.2.1 &&& y.2.1))
  let inv := fun (x : Nat × Nat × Nat) => (x.1, x.2.1, x.2.2 ^^^ x.2.1)
  let diff := fun (x y : Nat × Nat × Nat) =>
    let b := x.1 &&& y.1
    let d := x.2.1 ^^^ y.2.1
    let e := x.2.2 ^^^ y.2.2
    let z := (x.1 ^^^ y.1) ||| (b &&& (d ||| e))
    let m := choose b (choose d e (x.1 ^^^ x.2.1)) (choose x.1 x.2.1 y.2.1)
    let h := choose (x.2.1 &&& d) y.2.2 (x.2.2 ^^^ y.2.1)
    (z, m, choose b h (choose x.1 x.2.2 (y.1 ^^^ y.2.2)))
  let low := bits q
  let aa := fun i => A.getD i 0
  let xx := fun i => X.getD i 0
  let zz := fun i => Z.getD i 0
  let mut active := #[]
  let mut sx := 0
  let mut sz := 0
  for i in [:29] do
    let u := low ^^^ (aa i ||| xx i)
    active := active.push u
    sx := sx ||| (u <<< (q*i))
  for i in [:29] do
    let v := low ^^^ (aa i ||| zz i)
    active := active.push v
    sz := sz ||| (v <<< (q*(29+i)))
  let mut rows := #[]
  for t in [1:29] do
    let mut pos := 0
    let mut neg := 0
    let mut score := zero
    for i in [:29] do
      let j := (i+29-t)%29
      let f := (i+t)%29
      pos := pos ||| (aa j <<< (q*i)) ||| (zz j <<< (q*(29+i)))
      neg := neg ||| (xx f <<< (q*i)) ||| (aa f <<< (q*(29+i)))
      score := diff score (aa i &&& aa f, low, 0)
      score := diff score (xx i &&& xx f, 0, 0)
      score := diff score (zz i &&& zz f, 0, 0)
    let nz := ((pos ^^^ neg) &&& (sx ||| sz)) ||| (score.1 <<< (q*58))
    rows := rows.push (nz, score.2.1 <<< (q*58), neg ||| (score.2.2 <<< (q*58)))
  let b := low <<< (q*58)
  rows := rows.push (sx ||| b, 0, 0)
  rows := rows.push (sz ||| b, 0, b)
  for i in [:30] do
    let c := rows.getD i zero
    rows := rows.setIfInBounds i (c.1 ||| (low <<< (q*(59+i))), c.2)
  let area := bits (89*q)
  let ext := fun x => Id.run do
    let mut y := x &&& low
    for i in [:7] do y := y ||| (y <<< (q*2^i))
    return y &&& area
  let dup := fun (x : (Nat × Nat × Nat)) => (ext x.1, ext x.2.1, ext x.2.2)
  let get := fun j (x : (Nat × Nat × Nat)) =>
    (x.1 >>> (j*q), x.2.1 >>> (j*q), x.2.2 >>> (j*q))
  let mut flags := Array.replicate 58 0
  let mut lock := Array.replicate 30 0
  let mut pivot := #[]
  for index in [:59] do
    let j := if index == 58 then 58 else 57 - index
    if index == 58 then pivot := lock
    let mut chosen := zero
    let mut taken := 0
    let mut selected := #[]
    for i in [:30] do
      let c := rows.getD i zero
      let e := (c.1 >>> (q*j)) &&& ((lock.getD i 0 ||| taken) ^^^ low)
      let h := ext e
      selected := selected.push h
      chosen := select h c chosen
      lock := lock.setIfInBounds i (lock.getD i 0 ||| e)
      taken := taken ||| e
    flags := flags.setIfInBounds j (active.getD j 0 ^^^ taken)
    let scale := prod (dup (inv (get j chosen))) chosen
    for i in [:30] do
      let c := rows.getD i zero
      let row := diff c (prod (dup (get j c)) scale)
      rows := rows.setIfInBounds i (select (selected.getD i 0) scale row)
  return (rows, pivot, flags)

end ConductorDescent.SignSearch
