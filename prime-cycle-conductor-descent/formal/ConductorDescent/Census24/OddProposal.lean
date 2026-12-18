module

public import ConductorDescent.Census24.OddScreen

/-!
# Proposing the sign and scale instructions

The kernel rechecks both the assignments to all differences
and the changes of scale. The order of the proposed list of
representatives has no bearing on the result.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- Try each nontrivial assignment on the indicated magnitudes. -/
@[expose]
def signProposal (q : ℕ) (p as bs : List ℕ) : ℕ := Id.run do
  for i in [1:2^p.length] do
    let mut palette := 0
    for a in p, j in [:p.length] do
      if i.testBit j then
        palette := palette ||| (1 <<< a) ||| (1 <<< (q-a))
    let mut pos := 0
    let mut neg := 0
    for xs in [as,bs] do
      for a in xs do
        for b in xs do
          let bit := 1 <<< ((q+a-b)%q)
          if palette.testBit a == palette.testBit b then
            pos := pos ||| bit
          else neg := neg ||| bit
    if pos &&& neg == 0 then return neg
  return 0

/-- The retained palettes and packed instruction word. -/
@[expose]
def screenProposal (f : ℕ → List ℕ → List ℕ → List ℕ → ℕ)
    (q : ℕ) : List Palette × ℕ := Id.run do
  let mut ps := #[[1]]
  for a in [2:q/2+1] do
    ps := ps.push [1,a]
    for b in [a+1:q/2+1] do
      ps := ps.push [1,a,b]
      for c in [b+1:q/2+1] do
        ps := ps.push [1,a,b,c]
  let mut rs := #[]
  let mut codes := 0
  for p in ps.reverse do
    let as := 0 :: p.flatMap fun a => [a,q-a]
    let k := f q p as []
    codes := codes <<< 64
    if k != 0 then
      codes := codes + (2*k+1)
    else
      let mut best := p
      let mut unit := 1
      for d in [2:q/2+1] do
        let xs := (p.map (fun a => min (d*a%q) (q-d*a%q))).mergeSort
        if xs < best then
          best := xs
          unit := d
      if !rs.contains best then rs := rs.push best
      codes := codes + 2*unit
  return (rs.qsort.toList,codes)

end ConductorDescent.Census24.OddLabels
