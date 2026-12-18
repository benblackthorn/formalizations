module

public import ConductorDescent.Census24.OddRescale

/-!
# Checking the layout of a retained row

The low part of a record contains the two physical histograms,
with three bits for each multiplicity. The higher places are
reserved for the pairing information used by the refinement.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Block

namespace Parity

open Binary

/-- One cell of a two-column parent in a changed alphabet. -/
@[expose]
def cell (q k : ℕ) (l : List ℕ) (x y : Block) (i : ℕ) :=
  let d := k*i%(5*q)
  let m := oddCell q x y d
  if i < 5*q then Grid.copies q l d - m else m

/-- Packed histogram of both columns in the new alphabet. -/
@[expose]
def layout (q k : ℕ) (l : List ℕ) (x y : Block) :=
  pack 3 (cell q k l x y) (2*(5*q))

variable {q k : ℕ} [NeZero q] {hq : q.Coprime 5} {u : Word q} {x y : Block}
  {xs : Slots q}

private theorem cell_value (hu : Complete u) (ha : Listed u xs)
    (hx : Describes hq u 1 x) (hy : Describes hq u 2 y) (hp : Profile (reduce q ∘ u))
    (k i : ℕ) :
    cell q k (xs.map ZMod.val) x y i =
      columns 2 u (if i < 5*q then 0 else 1) (↑(k*i : ℕ)) := by
  have hh := Nat.mod_lt (k*i) (NeZero.pos (5*q))
  simp only [cell, whole_cell hu ha hh, odd_cell hx hy hp, ZMod.natCast_mod]
  split
  · rw [← total, Nat.add_sub_cancel]
  rfl

private theorem cell_small (hu : Complete u) (ha : Listed u xs)
    (hx : Describes hq u 1 x) (hy : Describes hq u 2 y) (hp : Profile (reduce q ∘ u))
    (k i : ℕ) : cell q k (xs.map ZMod.val) x y i < 2^3 := by
  have hh := Nat.mod_lt (k*i) (NeZero.pos (5*q))
  have hb := whole_lt ha (k*i%(5*q))
  rw [whole_cell hu ha hh, ← total] at hb
  simp only [cell, whole_cell hu ha hh, odd_cell hx hy hp]
  rw [← total]
  split <;> omega

theorem displayed (hu : Complete u) (ha : Listed u xs)
    (hx : Describes hq u 1 x) (hy : Describes hq u 2 y) (hp : Profile (reduce q ∘ u))
    (hk : k.Coprime (5*q)) {r : ℕ}
    (hr : piece r 0 (2*(5*q)*3) = layout q k (xs.map ZMod.val) x y) :
    Grid.Displays r (columns 2 (rescale (ZMod.unitOfCoprime k hk) u)) := by
  intro j hj d hd
  have hi : j*(5*q)+d < 2*(5*q) := by
    have hh := Nat.mul_le_mul_right (5*q) hj
    rw [Nat.succ_mul] at hh
    omega
  rw [Grid.cell, ← low_piece r (Grid.cell_end hi), hr, layout,
    piece_pack (by decide) (fun i _ => cell_small hu ha hx hy hp k i) hi,
    cell_value hu ha hx hy hp, rescale_columns, ZMod.coe_unitOfCoprime, Nat.cast_mul,
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  have he : (if j*(5*q)+d < 5*q then 0 else 1 : ZMod 2) = ↑j := by
    have hh : j = 0 ∨ j = 1 := by omega
    rcases hh with rfl|rfl
    · rw [Nat.zero_mul, Nat.zero_add, ite_eq_left hd, Nat.cast_zero]
    rw [Nat.one_mul, ite_eq_right (by omega), Nat.cast_one]
  rw [he]

end Parity

end ConductorDescent.Census24.OddLabels
