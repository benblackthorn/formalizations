module

public import ConductorDescent.Census24.OddRefine
public import ConductorDescent.Applications.PentagonSchedule
public import ConductorDescent.Applications.PentagonProposal

/-!
# Proposing parity records

Share rows under simultaneous changes of scale. The actual
comparison verifies both coverage and history compatibility
independently of this choice.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template
open Packed renaming Group → Block

namespace Parity

/-- Give a row its four parity scores as the forward history.
The opposite history is the list of complementary scores. -/
@[expose]
def tagged (q p letter places x : ℕ) : ℕ := Id.run do
  let mut active := 0
  let mut left := 0
  let mut right := 0
  for h in [1:5] do
    let mut a := 0
    let mut b := 0
    for i in [:2*(5*q)] do
      let n := (x >>> (3*i)) &&& 7
      if n == 0 then continue
      if i%q != 0 then active := 1
      let c := if i < 5*q then n else p-n
      a := a+c*letter^(h*i%(5*q))
      b := b+c*letter^(h*(5*q-i%(5*q))%(5*q))
    let score := a*b%p
    left := left+(score <<< ((h-1)*places))
    right := right+(((p+50-score)%p) <<< ((h-1)*places))
  return x+((left+((right+(active <<< (4*places))) <<< (4*places))) <<< (2*(5*q)*3))


/-- Enumerate triples and test the two parity conditions directly.
For each successful comparison use a scale adding the fewest new rows. -/
@[expose]
def suggest (tag : ℕ → ℕ) (q p z t : ℕ) (scales : List ℕ)
    (ts : List Template) : List ℕ := Id.run do
  let blocks := fun (l : List ℕ) (second : Bool) => Id.run do
    let a := (0::l).toArray
    let mut triples := []
    for i in [:3] do
      for j in [i+1:4] do
        for k in [j+1:5] do
          let triple := [a.getD i 0,a.getD j 0,a.getD k 0]
          if !triples.contains triple then triples := triple :: triples
    let mut out := #[]
    for x in triples do
      for y in triples do
        let w := x ++ y.map (fun b => (q-b)%q)
        let mask := w.foldl (fun u i => Nat.xor u (1 <<< i)) 0
        let d := if second then q-w.sum%q else w.sum
        out := out.push (mask*8+d%q,x,y)
    return out
  let score := fun (d : ℕ) (l : List ℕ) (back : Bool) =>
    let a := if back then 5-d else d
    z^a%p * (l.map fun x => t^(if back then (q-x)%q else x)%p).sum
  let signals := fun (d : ℕ) (b : Block) (back : Bool) =>
    score d b.1 back + score (5-d) b.2 back
  let amount := fun (x y : Block) =>
    let value := fun back => 1+2*(signals 1 x back+signals 2 y back)
    value false*value true
  let layout := fun (l : List ℕ) (x y : Block) (k : ℕ) => Id.run do
    let cells := #[[],x.1,y.1,y.2,x.2]
    let mut w := 0
    for i in [:5*q] do
      let d := k*i%(5*q)
      let n := (cells.getD (d%5) []).count (d%q)
      let c := (0::l).count (d%q) - (if d == 0 then 1 else 0)
      w := w+((c-n) <<< (3*i))+(n <<< (3*(5*q+i)))
    return w
  let mut rows := []
  for pair in ts do
    let xs := blocks pair.1 false
    let ys := blocks pair.2 true
    let mut ms := #[]
    for x in xs do
      for y in ys do
        if x.1 == y.1 then ms := ms.push (x.2,y.2)
    for m in ms do
      for n in ms do
        if (amount m.1 n.1 + amount m.2 n.2)%p != 50 then continue
        let mut best := 3
        let mut choice := []
        for k in scales do
          let x := layout pair.1 m.1 n.1 k
          let y := layout pair.2 m.2 n.2 k
          let a := if rows.contains x then 0 else 1
          let b := if rows.contains y then 0 else 1
          if a+b < best then
            best := a+b
            choice := [x,y]
        for row in choice do
          if !rows.contains row then rows := row :: rows
  return rows.map tag

end Parity

end ConductorDescent.Census24.OddLabels
