module

public import ConductorDescent.NineMotion.Middle.Coefficients
import Mathlib.Tactic.Eval
import Mathlib.Util.TermReduce

/-!
# Suggested multipliers for prefix bounds

For an assigned prefix of length d, nonnegative polynomials of
degree d on the fifteen sampled cosine values suggest useful
linear combinations. We try products with d distinct roots in
the sample and round their values to integers. Every resulting
test is checked with its own integer multipliers. Neither the
sample nor the rule for choosing it enters the proof.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Search

/-- Bit mask, free term, columns for costs and prefix, endpoint
coefficients and the proposed weights with the offset. -/
abbrev Fan := Nat × Int × Array Nat × Array Int × Int × Int × Nat

/-- Proposed integer multipliers and coefficients for each prefix length. -/
@[expose] def fans : Array Fan := eval% (Id.run do
  let q := (delta% kernelCoefficients).toArray
  let grid : Array Int := #[10000000000,9766205557,9075754197,7960930657,6473862848,4684084407,
    2675283385,541389086,-1617819966,-3701381553,-5611870654,-7259954919,
    -8568571762,-9476531712,-9941379572]
  let pay := (delta% multiplierCoefficients).toArray.map Int.toNat
  let mut sets : Array (Array (Array Nat)) := Array.replicate 14 #[]
  for mask in [1:32768] do
    let mut parity := 2
    let mut ok := true
    let mut roots := #[]
    for j in [:15] do
      if mask.testBit j then
        roots := roots.push (grid.getD j 0)
      else
        if parity == 2 then parity := roots.size%2
        if parity != roots.size%2 then
          ok := false
          break
    if !ok || roots.size ≥ 14 then continue
    let mut vals := #[]
    let mut peak := 0
    for j in [1:15] do
      let mut y := 1
      for x in roots do y := y*(x-grid.getD j 0).natAbs
      peak := max peak y
      vals := vals.push y
    let f := vals.map fun y => (256*y+peak/2)/peak
    sets := sets.modify (roots.size-1) (·.push f)
  let mut out := #[]
  for i in [:14] do
    let mut row := #[]
    for j in [:14] do
      let a := (i+1)*(j+1)%29
      row := row.push (pay.getD (min a (29-a)) 0)
    let mut tests := #[row,row.map (512-·)] ++ sets.getD i #[]
    if i == 13 then
      for j in [:14] do tests := tests.push ((Array.replicate 14 0).setIfInBounds j 1)
    let mut lanes := 0
    let mut tip := 0
    let mut b : Int := 0
    let mut fees : Array Nat := Array.replicate 14 0
    let mut terms : Array Int := Array.replicate i 0
    let mut pos : Int := 0
    let mut neg : Int := 0
    for a in [:tests.size] do
      let scale := 1 <<< (40*a)
      let f := tests.getD a #[]
      let mut code := 0
      let mut total := 0
      for j in [:14] do
        let y := f.getD j 0
        total := total+y
        fees := fees.modify j (· + y*scale)
        code := code ||| (y <<< (9*j))
      let mut c : Int := if a ≥ 2 && i == 13 then 0 else -2^30
      let mut coeff := #[]
      for j in [:14] do
        let mut x := 0
        for l in [:14] do
          let t := (j+1)*(l+1)%29
          x := x + (q.getD t 0+q.getD (29-t) 0)*(f.getD l 0 : Nat)
        coeff := coeff.push x
        if j > i || (a < 2 && j != i) then c := max c x
      for j in [:i] do
        terms := terms.modify j (· + (c-coeff.getD j 0)*scale)
      let w := c-coeff.getD i 0
      pos := pos + min w 0*scale
      neg := neg + max w 0*scale
      b := b + (2^39-1-10120*(total:Int) - (if 0 ≤ c then 60 else 45)*c)*scale
      tip := tip ||| ((code ||| ((c+2^25).toNat <<< 126)) <<< (152*a))
      lanes := lanes ||| (scale <<< 39)
    out := out.push (lanes,b,fees,terms,neg,pos,tip)
  return out)

end ConductorDescent.NineMotion.Middle.Search
