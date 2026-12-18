module

public import ConductorDescent.NineMotion.Middle.Third
import Mathlib.Algebra.Field.ZMod

/-!
# Listing the possible autocorrelations

A record is a list of two evaluations for each of fourteen
frequencies. Opposite time dilations of a fixed mask give
the same list, so remove duplicates for each fixed mask.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open OddCatalog Triples

/-- For n masks starting at a, list the distinct dilated records of each mask. -/
@[expose] def series (a n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i =>
    ((List.range 28).map fun j => record (a+i) (j+1)).eraseDups

variable {i a n : ℕ}

theorem in_series (hl : a ≤ i) (hu : i < a+n) {d : Site} (hd : d ≠ 0) :
    record i d.val ∈ series a n := by
  have hx := d.val_lt
  have hn : d.val ≠ 0 := fun he => hd (by simpa [he] using (ZMod.natCast_zmod_val d).symm)
  refine List.mem_flatMap.mpr ⟨i-a,List.mem_range.mpr (by omega),?_⟩
  rw [List.mem_eraseDups,Nat.add_sub_cancel' hl]
  exact List.mem_map.mpr ⟨d.val-1,List.mem_range.mpr (by omega),by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d.val)]⟩

theorem represented {U : Mask} (h : U.card = 4 ∨ U.card = 5) :
    ∃ u ∈ series 0 183, Represents u U := by
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨i,hi,d,b,hd,rfl⟩ := Pairs.cover h
  exact ⟨_,in_series (Nat.zero_le i) hi (inv_ne_zero hd),represents hi hd b⟩

theorem split_series (a n m : ℕ) :
    series a (n+m) = series a n ++ series (a+n) m := by
  unfold series
  rw [List.range_add,List.flatMap_append,List.flatMap_map]
  simp only [add_assoc]

/-- Propose the records from the membership bits. -/
@[expose] def suggest (seeds : List Nat) : List Nat := Id.run do
  let mut out := #[]
  for s in seeds do
    let mut count := Array.replicate 29 0
    for x in [:29] do
      if !s.testBit x then continue
      for y in [:29] do
        if s.testBit y then count := count.modify ((29+x-y)%29) (· + 1)
    let mut cells := #[0]
    for j in [1:29] do
      let mut a := 0
      let mut b := 0
      for t in [:29] do
        let k := (j*t)%29
        a := a + count.getD t 0 * 3^k
        b := b + count.getD t 0 * 2^k
      cells := cells.push (a%59 + 64*(b%233))
    let mut group := #[]
    for d in [1:29] do
      let mut row := count.getD 0 0
      for k in [:14] do
        row := (row <<< 14) + cells.getD (d*(14-k)%29) 0
      if !group.contains row then group := group.push row
    out := out ++ group
  return out.toList

end ConductorDescent.NineMotion.Middle.Square
