module

public import ConductorDescent.Census24.Parts
public import ConductorDescent.Census24.Packing

/-!
# A score in three table lookups

The largest split lists occur for small k. Grouping k adjacent
columns keeps the intermediate tables short at every level.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

/-- Length of one of the three tables. -/
@[expose]
def span (r : ℕ) (a : Frame) (j : ℕ) : ℕ := extent (splits r a) j (r/3)

/-- Paired forward and reverse contributions at a local address. -/
@[expose]
def entry (r : ℕ) (a : Frame) (j i : ℕ) : ℕ :=
  together (2*r) (part r a false j i) (part r a true j i)

/-- All entries for a block. -/
@[expose]
def blockTable (r : ℕ) (a : Frame) (j : ℕ) : ℕ :=
  table (2*bits (2*r)) (entry r a j) 0 (span r a j)

/-- Retrieve all three entries, then compute the correlation residue. -/
@[expose]
def score (r : ℕ) (a : Frame) (i : ℕ) : ℕ :=
  let k := r/3
  let x := span r a 0
  let y := span r a k
  let s := 2*bits (2*r)
  let l := fetch s (blockTable r a 0) (Nat.mod i x)
  let m := fetch s (blockTable r a k) (Nat.mod (Nat.div i x) y)
  let n := fetch s (blockTable r a (2*k)) (Nat.div (Nat.div i x) y)
  finish (2*r) (Nat.add (Nat.add l m) n)

variable {r i j : ℕ} {a : Frame}

theorem read_entry (hr : Step r) (hi : i < span r a j) :
    fetch (2*bits (2*r)) (blockTable r a j) i = entry r a j i := by
  have hp := hr.pos
  rw [blockTable, fetch_table (entry r a j) 0
    (fun u => together_lt (by omega : 0 < 2*r) _ _) hi,
    Nat.zero_add]

theorem score_eq {w : Word} (hr : Step r) (hw : Balanced w)
    (hi : i < width (splits r a) (r/3)) (ha : Reads (2*r) w (child r a i)) :
    (score r a i : ZMod (modulus (2*r))) =
      (transform (2*r) false w : ZMod (modulus (2*r))) * transform (2*r) true w := by
  let k := r/3
  let x := span r a 0
  let y := span r a k
  let z := span r a (2*k)
  change i < x*(y*z) at hi
  have hx : 0 < x := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hi)
  have ht : i/x < y*z := (Nat.div_lt_iff_lt_mul hx).mpr ((Nat.mul_comm _ x) ▸ hi)
  have hy : 0 < y := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt ht)
  have hz : i/x/y < z := (Nat.div_lt_iff_lt_mul hy).mpr ((Nat.mul_comm _ y) ▸ ht)
  have hp := hr.pos
  change (finish (2*r) (fetch _ (blockTable r a 0) (i%x) +
    fetch _ (blockTable r a k) (i/x%y) +
    fetch _ (blockTable r a (2*k)) (i/x/y)) : ZMod (modulus (2*r))) = _
  rw [read_entry hr (Nat.mod_lt _ hx), read_entry hr (Nat.mod_lt _ hy),
    read_entry hr hz, entry, entry, entry, finish_three (by omega),
    ← transform_parts hr hw ha false, ← transform_parts hr hw ha true]
  rfl

end ConductorDescent.Census24
