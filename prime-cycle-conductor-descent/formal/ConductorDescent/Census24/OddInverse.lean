module

public import ConductorDescent.Census24.OddRank
public import ConductorDescent.Applications.CensusTable
public import Mathlib.Tactic.Eval

/-!
# Proposing a left inverse after omitting one column

Leave site one of the second row free. Use elimination over each field
to compute a linear combination for every other site.
If the free column is itself a pivot, add that
pivot row so that all the other coefficients there are units.
Combine the proposals by the Chinese remainder theorem. Only
the checked relations enter the proof.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Linear

/-- An integer implementation of the matrix for preparing the proposal. -/
@[expose]
def sample (xs ys j k : ℕ) : ℕ :=
  let digit := fun i =>
    ((if k < 24 then xs else ys) / 10^(23-i%24))%10
  let compare := fun x y d =>
    (if x == d then 1 else 0) + (if y == d then 23937864950 else 0)
  if j < 8 then
    if k/24 != j/4 then 0 else
      let x := digit k
      (if x == j%4+1 then 1 else 0) + (if x == 0 then 23937864950 else 0)
  else
    let t := (j-8)/5+1
    compare ((digit k+5-digit (k+24-t))%5) ((digit (k+t)+5-digit k)%5) ((j-8)%5)

/-- Propose coefficients for forty-seven sites and put zero at the free site. -/
@[expose]
def proposal (matrix : ℕ → ℕ → ℕ) : List ℕ := Id.run do
  let mut ans := Array.replicate (48*68) 0
  let total := 23937864951
  let mut orig := #[]
  for j in [:68] do
    let mut xs := #[]
    for i in [:48] do
      xs := xs.push (matrix j i)
    for i in [:68] do
      xs := xs.push (if i == j then 1 else 0)
    orig := orig.push xs
  for q in [3,7,11,13,17,19,23,29,37] do
    let inv := fun x => (List.range q).find? (fun j => j*x%q == 1) |>.getD 0
    let u := (total/q) * inv (total/q)
    let mut rows := orig.map fun xs => xs.map (·%q)
    let mut order := #[]
    for i in [:48] do
      if i != 25 then order := order.push i
    order := order.push 25
    let mut pivots := #[]
    for i in order do
      let t := pivots.size
      let mut j := t
      for k in [t:68] do
        if (rows[k]!)[i]! != 0 then
          j := k
          break
      let f := inv ((rows[j]!)[i]!)
      if f == 0 then continue
      let pivot := rows[j]!.map fun x => f*x%q
      rows := rows.set! j rows[t]!
      rows := rows.set! t pivot
      pivots := pivots.push i
      for k in [:68] do
        if k == t then continue
        let b := q - (rows[k]!)[i]!
        if b != q then
          rows := rows.set! k (Array.zipWith (fun x y => (x+b*y)%q) rows[k]! pivot)
    for i in pivots, t in [:pivots.size] do
      if i == 25 then continue
      for j in [:68] do
        let a := (rows[t]!)[j+48]!
        let b := if pivots.size == 48 then (rows[47]!)[j+48]! else 0
        ans := ans.modify (68*i+j) (fun x => (x+u*(a+b))%total)
  let mut out := #[]
  for i in [:48] do
    let mut c := 0
    for j in [:68] do
      c := (c <<< 36) + ans[68*i+67-j]!
    out := out.push c
  return out.toList

end Linear

end ConductorDescent.Census24.OddLabels
