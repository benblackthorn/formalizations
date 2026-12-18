module

public import ConductorDescent.NineMotion.Unequal.HoleFamily

/-!
# Proposing the large products

For each centered set of holes, find sufficiently large complements
in parallel on the list of ten-site masks. Try every possible deletion
from each such complement. Put first those products whose rounded
mass does not exceed the joint budget. The certificates check every
membership restriction and the order and cardinality separately.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

/-- Build an unverified page for the indicated interval of hole indices. -/
@[expose]
def generate (first last : Nat) (tenBank holeBank : List (List Nat)) :
    List (List Nat) := Id.run do
  let decode := fun (L : List (List Nat)) =>
    (Array.range 29).map fun j => (L.getD j []).foldr (fun x y => x ||| (y <<< 4096)) 0
  let tenCols := decode tenBank
  let holeCols := decode holeBank
  let read := fun (C : Array Nat) (i : Nat) => Id.run do
    let mut x := 0
    for j in [:29] do
      if (C.getD j 0).testBit i then x := x ||| (1 <<< j)
    return x
  let full := (1 <<< 29) - 1
  let cover := (1 <<< 24739) - 1
  let mut weights := #[0]
  for i in [1:32768] do
    weights := weights.push (weights.getD (i / 2) 0 + i % 2)
  let pop := fun x => weights.getD (x >>> 15) 0 + weights.getD (x &&& 32767) 0
  let mut products := #[]
  for i in [first:last] do
    let H := read holeCols i
    let hs := (List.range 29).filter fun j => H.testBit j
    let b := 14 - hs.length
    let mut allowed := #[]
    let mut r := Array.replicate 5 0
    for j in [:29] do
      let z := hs.foldl (fun v h => v ||| tenCols.getD ((j+h)%29) 0) 0
      let mut carry := cover ^^^ z
      allowed := allowed.push carry
      for k in [:5] do
        let old := r.getD k 0
        r := r.setIfInBounds k (old ^^^ carry)
        carry := carry &&& old
    let low := if b == 10 then 0 else r.getD 0 0
    let mut ok := r.getD 4 0 ||| (r.getD 3 0 &&& (r.getD 2 0 ||| r.getD 1 0 ||| low))
    while ok > 0 do
      let j := ok.log2
      ok := ok - (1 <<< j)
      let U := read tenCols j
      let L := read allowed j
      let spare := pop L - b
      let mut drops := (Array.replicate (spare+1) #[]).setIfInBounds 0 #[0]
      for t in [:29] do
        if L.testBit t then
          for k in [:spare] do
            let n := spare-k
            let mut bucket := drops.getD n #[]
            for x in drops.getD (n-1) #[] do bucket := bucket.push (x ||| (1 <<< t))
            drops := drops.setIfInBounds n bucket
      for x in drops.getD spare #[] do
        let V := L ^^^ x
        let mut y := V
        let mut score := 0
        for _ in [:29] do
          let g := pop (U &&& y)
          if g > 0 then score := score+1
          if g > 5 then score := score+1
          y := ((y <<< 1) &&& full) ||| (y >>> 28)
        let high := if score ≤ 5+2*b then 0 else 1
        products := products.push ((high <<< 87) ||| (H <<< 58) ||| (U <<< 29) ||| V)
  products := products.qsort
  let mut out := []
  for j in [:87] do
    let mut digits := []
    let mut x := 0
    for i in [:products.size] do
      if (products.getD i 0).testBit j then x := x ||| (1 <<< (i % 8192))
      if (i+1) % 8192 == 0 then
        digits := x :: digits
        x := 0
    if products.size % 8192 != 0 then digits := x :: digits
    out := digits.reverse :: out
  return out.reverse

end ConductorDescent.NineMotion.Unequal
