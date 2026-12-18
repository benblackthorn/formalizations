module

public import ConductorDescent.NineMotion.Middle.Coefficients
public import Mathlib.Tactic.Eval
import Mathlib.Util.TermReduce

/-!
# Proposing the surviving words

The interval search needs its input in increasing numerical order.
We suggest that list by computing signs in blocks of 59,049.
Each block fits in a single integer. The later proofs recheck
each proposed key and the total number supplied.

The proofs read the packed integer with `delta%`. No program
needs the decimal expansion in generated C code.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Search

/-- Proposed skew keys packed in increasing order in 28-bit fields. -/
@[expose] noncomputable def menu : Nat := eval% (Id.run do
  let q := (delta% kernelCoefficients).toArray
  let pay := (delta% multiplierCoefficients).toArray
  let n := 59049
  let repeatOne := fun m w : Nat => ((1 <<< (m*w))-1)/((1 <<< w)-1)
  let line := repeatOne n 32
  let bias := (line : Int)*2^31
  let signs := fun x : Int => ((bias+x).toNat >>> 31) &&& line
  let absolute := fun x : Int =>
    let s := signs x
    2*(((bias+x).toNat &&& (s*(2^32-1)) : Nat) : Int)-2*2^31*s-x
  let mut packed := 89478485
  let mut start := 28
  for p in [:54] do
    let mut z := 0
    let mut pos := #[]
    let mut neg := #[]
    let mut nil := #[]
    let mut k := #[]
    let mut ab := #[]
    for i in [:14] do
      let base := fun d : Nat =>
        if i == 0 then (if d == 2 then line else 0)
        else if i ≤ 10 then
          repeatOne (3^(10-i)) (3^i*32) * repeatOne (3^(i-1)) 32 <<< (d*3^(i-1)*32)
        else if p / 3^(i-11)%3 == d then line else 0
      let a := base 2
      let b := base 0
      let c := line ^^^ (a ||| b)
      pos := pos.push a
      neg := neg.push b
      nil := nil.push c
      let e := if i == 0 then (p/27)*line else 0
      k := k.push ((a:Int)-b+e)
      ab := ab.push ((a:Int)+b+e)
      z := z ||| ((2*a+c+e) <<< (2*((i+13)%14)))
    let mut keep := line
    if p < 27 then
      for d in [2:29] do
        let mut gt := 0
        for r in [:14] do
          let j := 13-r
          let a := (j+1)*d%29
          let i := min a (29-a)-1
          let x := nil.getD i 0
          let y := nil.getD j 0
          gt := gt ^^^ ((x ^^^ y) &&& (x ^^^ gt))
          let x := (if a ≤ 14 then pos else neg).getD i 0
          let y := pos.getD j 0
          gt := gt ^^^ ((x ^^^ y) &&& (x ^^^ gt))
        keep := keep &&& (line ^^^ gt)
    let mut fees := #[]
    let mut sum := 0
    for j in [:14] do
      let mut x := 0
      for i in [:14] do
        let t := ((i+1)*(j+1))%29
        x := x + (k.getD i 0)*(q.getD t 0-q.getD (29-t) 0)
      let h := absolute x
      fees := fees.push h
      sum := sum + h
    keep := keep &&& signs (96140*(line:Int)-sum)
    for i in [:14] do
      let mut x := 0
      for j in [:14] do
        let t := ((i+1)*(j+1))%29
        x := x + pay.getD (min t (29-t)) 0 * fees.getD j 0
      let a := 11860560*(line:Int)+3725443*ab.getD i 0-x
      let b := 37626880*(line:Int)-3730963*ab.getD i 0-512*sum+x
      let mut good := 0
      for s in [:6] do
        good := good ||| (signs (a+7450886*s*line) &&& signs (b-7461926*s*line))
      keep := keep &&& good
    let mut v := 0
    let mut place := 0
    for block in [:(n+255)/256] do
      let cell := (keep >>> (8192*block)) &&& (2^8192-1)
      if cell == 0 then continue
      let data := (z >>> (8192*block)) &&& (2^8192-1)
      for r in [:256] do
        if cell.testBit (32*r) then
          v := v ||| (((data >>> (32*r)) &&& (2^28-1)) <<< place)
          place := place+28
    packed := packed ||| (v <<< start)
    start := start + place
  return packed)

end ConductorDescent.NineMotion.Middle.Search
