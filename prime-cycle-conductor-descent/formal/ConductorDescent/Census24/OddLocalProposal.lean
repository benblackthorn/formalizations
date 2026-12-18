module

public import ConductorDescent.Census24.OddRetention
public import ConductorDescent.Census24.OddProposal

/-!
# Proposing edge and sign obstructions

Only an unproved proposal is computed here. Each implication
to purity checks the row pairs, the obstructions and the list
of surviving inventories against the template theorem.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template

/-- An instruction word and the list of inventory pairs that remain. -/
abbrev Record := ℕ × List Template

/-- Find unique directed differences first, then try the sign test. -/
@[expose]
def localProposal (f : ℕ → List ℕ → List ℕ → List ℕ → ℕ)
    (g : ℕ → List Template) (q : ℕ) (p : List ℕ) : Record := Id.run do
  let read := fun i =>
    if i == 0 then 0 else
      let a := p.getD ((i-1)/2) 0
      if i%2 == 1 then a else q-a
  let mut ns := 0
  let mut out := []
  for (is,js) in (g p.length).reverse do
    let a := is.map read
    let b := js.map read
    let mut many := 0
    let mut seen := 0
    let mut info := #[]
    for (row,t) in [(0::a,2),(0::b,0)] do
      for x in row do
        for y in row do
          if x == y then continue
          let u := 1 <<< ((q+x-y)%q)
          if u &&& seen != 0 then
            many := many ||| u
          else
            info := info.push (u,t+4*x+256*y)
            seen := seen ||| u
    let mut k := 0
    for (u,h) in info do
      if u &&& many == 0 then
        k := h
        break
    if k == 0 then
      let s := f q p (0::a) (0::b)
      if s == 0 then
        out := (a,b) :: out
      else k := 2*s+1
    ns := (ns <<< 64) + k
  return (ns,out)

end ConductorDescent.Census24.OddLabels
