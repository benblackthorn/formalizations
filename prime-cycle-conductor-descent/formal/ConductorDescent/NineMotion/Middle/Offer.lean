module

public import ConductorDescent.NineMotion.Middle.Harvest

/-!
# Preparing the list to be verified for one first mask

This proposes time profiles only. Each list is subsequently
compared with the result of the checked enumeration. The
proposer can use a spare high bit to compare the weighted
sums in parallel.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

/-- The seed, the subset columns and the targets are suggestions. -/
@[expose] def offer (s n : Nat) (subsets : List (List Nat)) (targets : List Nat) :
    List Nat := Id.run do
  let q := (delta% kernelCoefficients).toArray
  let unit := ((1 <<< (18*n))-1) / ((1 <<< 18)-1)
  let mut fixed := #[]
  let mut free := #[]
  let mut pos := 0
  for i in [:29] do
    if s.testBit i then
      fixed := fixed.push unit
      free := free.push 0
    else
      fixed := fixed.push 0
      let chunks := subsets.getD pos []
      free := free.push (chunks.foldr (fun a b => a ||| (b <<< 16384)) 0)
      pos := pos+1
  let mut counts := #[]
  let mut left : Array Int := #[]
  for t in [:29] do
    let mut value := 0
    let mut c : Int := 0
    for j in [:29] do
      let k := (j+t)%29
      let x := fixed.getD k 0
      let y := free.getD j 0
      value := value + (x &&& (fixed.getD j 0 ||| y)) + (free.getD k 0 &&& y)
      if s.testBit k && s.testBit j then c := c+1
    counts := counts.push value
    left := left.push c
  let mut samples := #[]
  let mut needed := 0
  for k in [:28] do
    let j := if k < 14 then k+1 else 42-k
    let mut value : Int := 0
    let mut c : Int := 0
    for t in [:29] do
      let w := q.getD ((j*t)%29) 0
      value := value + w * Int.ofNat (counts.getD t 0)
      c := c + w * left.getD t 0
    if k < 14 then needed := needed + ((3*c.toNat) <<< (22*k))
    samples := samples.push value.toNat
  let half := (1 <<< 308)-1
  let top := (half / ((1 <<< 22)-1)) <<< 21
  let guard := unit <<< 17
  let mut out := #[]
  for z in targets do
    let pair := (z &&& half) + ((z >>> 308) &&& half)
    if ((2*pair+top-needed) &&& top) != top then continue
    let mut remaining := guard
    for k in [:28] do
      if remaining == 0 then break
      let b := (z >>> (22*k+9))%8192
      if b ≥ 255 then continue
      let ok := (131072+(b+1)*512-1)*unit - samples.getD k 0
      remaining := remaining &&& ok
    let mut batch := #[]
    while remaining != 0 do
      let j := remaining.log2
      let a := j/18
      let mut used := 0
      for t in [:29] do
        used := used + (((counts.getD t 0 >>> (18*a)) % (1 <<< 18)) <<< (6*t))
      batch := batch.push (a%3000*18+a/3000,(z >>> 616)-used)
      remaining := remaining - (1 <<< j)
    for e in batch.qsort (fun a b => a.1 < b.1) do
      out := out.push e.2
  return out.toList

/-- The result of the enumeration, including coverage of the second mask. -/
@[expose] def checked (i : ℕ) (data : List ℕ) : Prop :=
  sorted i ∧ residuals i = data

theorem checked.member {i r : ℕ} {d : Site} {T U V : Mask} {data : List ℕ}
    (h : checked i data) (hm : Pairs.Match i r d T U V) : code U V ∈ data :=
  h.2 ▸ contains h.1 hm

end ConductorDescent.NineMotion.Middle.Rows
