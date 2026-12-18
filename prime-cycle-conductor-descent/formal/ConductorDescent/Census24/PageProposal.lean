module

public import ConductorDescent.Census24.RootPages
public import Mathlib.Tactic.Eval

/-!
# Proposing the initial pages

First enumerate the content-compatible columns. For each allowed
first and second column, compute the forward and reverse base-256
evaluations by their fifteen individual places.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- Data for a consecutive interval of the first columns. -/
def pageProposal (start len : ℕ) : List Page := Id.run do
  let mut pool := #[]
  for u in [:9] do
    for v in [:9-u] do
      for w in [:9-u-v] do
        for x in [:9-u-v-w] do
          let a := u + 16 * (v + 16 * (w + 16 * (x + 16 * (8-u-v-w-x))))
          if (0xDDDDC-a) &&& 0x88888 == 0x88888 then pool := pool.push a
  let first := pool.filter fun x => (x >>> 4) % 16 ≥ 2
  let mut result := #[]
  let mask := 2^4096-1
  for i in [start:min first.size (start+len)] do
    let x := first.getD i 0
    let u := (x >>> 4) % 16
    let mut value := 0
    let mut count := 0
    for y in pool do
      let v := (y >>> 4) % 16
      if u < v || 2*u+v ≤ 5 then continue
      if (0xDDDDC-x-y) &&& 0x88888 != 0x88888 then continue
      let z := 0x55554-x-y
      let mut a := 0
      let mut b := 0
      for (j,c) in [(0,x),(1,y),(2,z)] do
        for d in [:5] do
          let n := (c >>> (4*d)) % 16
          let t := (5*j+3*d)%15
          a := a + (n <<< (8*t))
          b := b + (n <<< (8*((15-t)%15)))
      let tag := a*b % (2^120-1)
      let e := x + (y <<< 20) + (z <<< 40) + (tag <<< 60)
      value := value + (e <<< (count*180))
      count := count + 1
    let mut digits := #[]
    for j in [:(180*count+4095)/4096] do
      digits := digits.push ((value >>> (4096*j)) &&& mask)
    result := result.push (count,digits.toList)
  return result.toList

/-- Proposed pages for all 187 first columns. -/
@[expose]
def initialPages : List Page := eval% ((delta% pageProposal) 0 187)

theorem initial_checked : Presents firsts initialPages := by
  apply presents_of_pages
  decide +kernel

end ConductorDescent.Census24
