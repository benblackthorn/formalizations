module

public import ConductorDescent.Census24.Matching

/-!
# Proposing the ordered sequence and its matches

The generator sorts by the two keys, breaking ties by address.
It gives a fresh color to each group meeting both sides. The
kernel check depends only on the resulting finite data.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Group → Rectangle

/-- Packet data and the proposed rectangles of matching addresses. -/
abbrev Report := Packets × List Rectangle

/-- An untrusted proposal from two numerical key functions. -/
@[expose]
def propose (n m : ℕ) (f g : ℕ → ℕ) : Report := Id.run do
  let mut rows := #[]
  for i in [:n] do rows := rows.push ((f i <<< 16) + i)
  for j in [:m] do rows := rows.push ((g j <<< 16) + (n+j))
  rows := rows.qsort
  let mut cells := #[]
  let mut groups := #[]
  let mut start := 0
  for i in [:rows.size] do
    if i < start then continue
    let key := rows.getD i 0 >>> 16
    let mut left := []
    let mut right := []
    for j in [i:rows.size] do
      let v := rows.getD j 0
      if v >>> 16 != key then break
      start := j+1
      let k := v%65536
      if k < n then left := k::left else right := (k-n)::right
    let c := if left.isEmpty then 1 else if right.isEmpty then 0 else groups.size+2
    if c ≥ 2 then groups := groups.push (left.reverse, right.reverse)
    for j in [i:start] do
      cells := cells.push (rows.getD j 0 % 65536 + (c <<< 16))
  let mut packets := #[]
  for i in [:(cells.size+127)/128] do
    let mut data := 0
    let k := min 128 (cells.size-128*i)
    for j in [:k] do
      data := (data <<< 32) + cells.getD (128*i+j) 0
    packets := packets.push (k-1,data)
  return (packets.toList,groups.toList)

/-- Propose a binary split from the parent columns.

The tuple order has the earliest column varying fastest. For each
choice add the two new place values before multiplying and reducing.
The kernel uses independent tables for the same address space. -/
@[expose]
def proposal (combine : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Report)
    (r : ℕ) (a b : ℕ) : Report := Id.run do
  let s := 2*r
  let mod := 2^(40*s)-1
  let weight := fun j d => 2^(8*((5*j+s*d)%(5*s)))
  let mut goal := 0
  for t in [:24] do
    for d in [:5] do
      let c := if t == 0 then (if d == 0 then 48 else 0) else (if d == 0 then 8 else 10)
      goal := goal + c * weight (24-t) d
  let h := 12/r
  let mut cols := #[]
  for u in [:h+1] do
    for v in [:h-u+1] do
      for w in [:h-u-v+1] do
        for x in [:h-u-v-w+1] do
          cols := cols.push (u + 16 * (v + 16 * (w + 16 * (x + 16 * (h-u-v-w-x)))))
  let make := fun (ps : ℕ) => Id.run do
    let get := fun j => (ps >>> (20*j)) &&& 0xFFFFF
    let mut cut := 0
    for j in [:r] do
      if get j &&& 0x11111 != 0 then cut := j
    let mut entries := #[(0,0)]
    for j in [:r] do
      let p := get j
      let mut next := #[]
      for x in cols do
        if (p+0x88888-x) &&& 0x88888 != 0x88888 then continue
        if j == cut && 2*x > p then continue
        let mut left := 0
        let mut right := 0
        for (t,c) in [(j,x),(r+j,p-x)] do
          for d in [:5] do
            let m := (c >>> (4*d)) &&& 15
            left := left + m * weight t d
            right := right + m * weight (s-t) (5-d)
        for (f,g) in entries do
          next := next.push (f+left,g+right)
      entries := next
    return entries.map (fun e => e.1 * e.2 % mod)
  let first := make a
  let second := make b
  let need := goal%mod + mod
  return combine first.size second.size (fun i => first.getD i 0)
    (fun j => (need - second.getD j 0) % mod)

/-- Checking the data suffices, regardless of the proposal function. -/
theorem verified {r : ℕ} {m n : Menu} (p : Report)
    (h : audit r m n p.2 p.1 = true) : Complete r m n p.2 :=
  audit_complete h

end ConductorDescent.Census24
