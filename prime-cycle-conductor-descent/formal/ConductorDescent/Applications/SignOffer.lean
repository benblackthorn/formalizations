module

public import ConductorDescent.Applications.SignGreedy

/-!
# Constructing the proposed sequence of tests

Start with nine shared signs and six rows. Increase the number
of signs or equations on the smaller sets passed forward.
No output is accepted without checking the original equations.
-/

public section

namespace ConductorDescent.SignSearch

/-- Propose weights for every restoration in one range of addresses. -/
@[expose]
def offer (elim : Nat → Array Nat → Array Nat → Array Nat → Reduction)
    (greedy : Nat → Nat → Nat → Reduction → Block)
    (parts : List (List Nat)) (a w n k positive : Nat) : List Block := Id.run do
  -- The first disjoint record has just one restoration. Its six
  -- weight vectors fit into three 180-bit planes.
  if a == 22234 && w == 1 && k == 0 then
    let f := 0xbcc11
    let v := 0xfff03fbbeffbdbef7f6fbfdfc797ef7ffdffdfffbffea |||
      (0xf1eb2011a77e28a2009b42f471ca63fb3a0fa3ee1984c <<< 180) |||
      (0x56cbd2277c56bdd0f8b0f46c3cfd66ffeec6ae8dd4f8f <<< 360)
    let sites := (List.range 58).map fun i => (f >>> i) &&& 1
    let cols := (List.range 90).map fun i => [(v >>> (i*6)) &&& 63]
    return [(5, 9, [], sites, cols)]
  let bits := fun j => 2 ^ j - 1
  let choose := fun (t x y : Nat) => y ^^^ (t &&& (x ^^^ y))
  let mut bank := #[]
  for group in parts do
    let mut x := 0
    for z in group.reverse do x := (x <<< 4096) ||| z
    bank := bank.push x
  let cut := fun h j => bank.getD (h + j) 0 >>> a &&& bits w
  -- Enumerate equal-population masks in increasing numerical order.
  let list := fun m d => Id.run do
    let mut x := bits d
    let mut out := #[]
    for _ in [:1140] do
      if x ≥ 2^m then break
      out := out.push x
      if d == 0 then break
      let b := x ^^^ (x &&& (x-1))
      let u := x + b
      x := u ||| (((u ^^^ x) / b) >>> 2)
    return out
  let mut choices := #[]
  if positive == 6 then
    choices := list n k
  else
    for t in list (n/2) (k-positive) do
      for l in list (n/2) positive do choices := choices.push ((t <<< (n/2)) ||| l)
  let mut G := Array.replicate n 0
  for i in [:choices.size] do
    let mask := bits w <<< (i*w)
    for j in [:n] do
      if (choices.getD i 0).testBit j then G := G.setIfInBounds j (G.getD j 0 ||| mask)
  let mut q := w * choices.size
  let copies := bits q / bits w
  let expand := fun i => i * copies
  let mut counts := Array.replicate (n + 1) 0
  counts := counts.setIfInBounds 0 (bits w)
  let mut A := #[]
  let mut X := #[]
  let mut Z := #[]
  for i in [:29] do
    let h := bits w ^^^ (cut 58 i ||| cut 29 i ||| cut 0 i)
    let mut g := 0
    let mut active := 0
    for j in [:n+1] do
      let old := counts.getD j 0
      g := g ||| (expand (old &&& h) &&& G.getD j 0)
      counts := counts.setIfInBounds j (choose h active old)
      active := old
    let aa := expand (cut 58 i)
    let xx := expand (cut 0 i) ||| g
    let zz := expand (cut 29 i) ||| g
    A := A.push aa
    X := X.push xx
    Z := Z.push zz
  let mut result := []
  for stage in [:3] do
    if q == 0 then break
    let d := if stage == 0 then 9 else if stage == 1 then 10 else 13
    let r := if stage == 0 then 6 else if stage == 1 then 7 else 11
    let step := greedy q r d (elim q A X Z)
    result := step :: result
    let ids := step.2.2.1
    q := ids.length
    if q == 0 then break
    let shrink := fun (x : Nat) => Id.run do
      let mut y := 0
      for i in ids.reverse do y := y*2 + (x.testBit i).toNat
      return y
    A := A.map shrink
    X := X.map shrink
    Z := Z.map shrink
  return result.reverse

end ConductorDescent.SignSearch
