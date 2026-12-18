module

public import ConductorDescent.Census24.PositiveTally

/-!
# Proposing compact quarter receipts

Read the two lists of slots and apply the forty tests. Harvest
the low bits by successively removing the gaps between them.
The receipt test recomputes the allowed positions and checks the count bound.

The caller unfolds `propose` when generating a receipt. Keeping it
noncomputable here avoids emitting the 213906-field mask as a
decimal literal in the native build.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

/-- Propose the compact positions and their number for one parent. -/
@[expose]
noncomputable def propose (ps : List ℕ) (ts : List (ℕ × ℕ)) (x : ℕ) : ℕ × ℕ := Id.run do
  let mask := delta% units
  let un := mask 462
  let all := mask 213906
  let slots := fun (j : ℕ) =>
    let ds := List.range 25
    let size := fun (d : ℕ) => (x >>> (3*(j*25+d))) &&& 7
    let order := match ds.find? (fun d => size d == 1) with
      | some d => d :: ds.erase d
      | none => ds
    order.flatMap fun d => List.replicate (size d) d
  let bad := fun (l : List ℕ) =>
    (List.range 11).foldr (fun i u =>
      if l.getD i 0 == l.getD (i+1) 0 then
        (ps.getD i 0 &&& (un-ps.getD (i+1) 0)) ||| u
      else u) 0
  let repeatTo := fun (n a : ℕ) => Id.run do
    let mut y := a
    let mut w := 17*n
    for _ in [:9] do
      y := y ||| (y <<< w)
      w := w+w
    return y
  let value := fun (l : List ℕ) (w : ℕ) => Id.run do
    let mut s := 0
    let mut t := 0
    for i in l, u in ps do
      let z := (w >>> (12*i)) &&& 4095
      let h := if z > 1610 then z-1610 else 1610-z
      let a := if z > 1610 then u else un-u
      s := s+h*a
      t := t+h
    let v := 2*s+(32768-t)*un
    let m := ((v &&& (32768*un)) >>> 15)*32767
    return (v &&& m) ||| ((65536*un-v) &&& (32767*un-m))
  let xs := slots 0
  let ys := slots 1
  let mut failed := repeatTo 462 (bad xs) ||| repeatTo 463 (bad ys ||| (1 <<< (17*462)))
  for (p,q) in ts do
    let a := repeatTo 462 (value xs p)
    let b := repeatTo 463 (value ys q)
    failed := failed ||| ((a+b+54151*all) >>> 16)
  let mut word := all ^^^ (all &&& failed)
  let z := word%17179869183
  let n := (z &&& 131071)+(z >>> 17)
  let mut d := 1
  for i in [:18] do
    let mut m := (1 <<< (2*d))-1
    let mut w := 34*d
    for _ in [:17-i] do
      m := m ||| (m <<< w)
      w := w+w
    word := (word ||| (word >>> (16*d))) &&& m
    d := d+d
  return (word,n)

end ConductorDescent.Pentagon.Positive
