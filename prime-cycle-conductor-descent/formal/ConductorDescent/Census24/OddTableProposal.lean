module

public import ConductorDescent.Census24.OddTemplates
public import Mathlib.Tactic.Eval

/-!
# Proposing the four tables of signed indices

Check each proposed table by equality with the direct enumeration.
Subsequent checks can then reuse the list without enumerating it
again for each prime.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template

/-- Propose all template pairs in the required order. -/
@[expose]
def tableProposal (b : ℕ) : List Template := Id.run do
  let n := b*2 + 1
  let mut rows := #[]
  for i in [:n] do
    for j in [i:n] do
      for k in [j:n] do
        for r in [k:n] do
          let l := [i,j,k,r]
          let mut x := 0
          let mut y := 0
          let mut represented := 0
          let mut doubled := 0
          for a in l do
            let c := if a == 0 then 0 else if a%2 == 1 then a+1 else a-1
            let bit := 1 <<< ((a+1)/2)
            x := x + (1 <<< (3*a))
            y := y + (1 <<< (3*c))
            doubled := doubled ||| (represented &&& bit)
            represented := represented ||| bit
          if x ≤ y then rows := rows.push (l,x,represented,doubled)
  let mask := 2^(b+1)-2
  let mut ps := #[]
  for (x,u,s,t) in rows do
    for (y,v,h,k) in rows do
      if u > v then continue
      if (s &&& h ||| t ||| k) &&& mask == mask then
        ps := ps.push (x,y)
  return ps.toList

end ConductorDescent.Census24.OddLabels
