module

public import ConductorDescent.Census24.OddDecision
public import ConductorDescent.Applications.PentagonInitial

/-!
# Reading the surviving parity columns

The two meetings specify the odd-site counts. Subtract them
from the physical counts of the inventory to get the even-site
counts. This reconstructs the parent for the next refinement.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Block

namespace Parity

/-- The list over one projected digit in the odd column. -/
@[expose]
def group (x y : Block) (i : ℕ) : List ℕ :=
  if i == 1 then x.1 else if i == 4 then x.2 else
  if i == 2 then y.1 else if i == 3 then y.2 else []

/-- The physical odd count at a full digit. -/
@[expose]
def oddCell (q : ℕ) (x y : Block) (d : ℕ) := (group x y (d%5)).count (d%q)

variable {q : ℕ} [NeZero q] {hq : q.Coprime 5} {u : Word q} {x y : Block}

private theorem Realizes.count {d : ZMod 5} {l : List ℕ}
    (h : Realizes hq u d l) (a : ZMod q) : l.count a.val = pick hq u d a := by
  obtain ⟨xs,rfl,hx⟩ := h
  rw [List.count_map_of_injective _ _ (ZMod.val_injective q), hx]

private theorem group_count (hx : Describes hq u 1 x) (hy : Describes hq u 2 y)
    (hp : Profile (reduce q ∘ u)) (d : ZMod 5) (a : ZMod q) :
    (group x y d.val).count a.val = pick hq u d a := by
  have he : d = 0 ∨ d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 :=
    (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = -1 ∨ i = 2 ∨ i = -2) d
  rcases he with rfl|rfl|rfl|rfl|rfl
  · rw [pick, empty hp (pairDigit_reduce hq 0 a)]
    rfl
  · exact hx.1.count a
  · exact hx.2.count a
  · exact hy.1.count a
  · exact hy.2.count a

theorem odd_cell (hx : Describes hq u 1 x) (hy : Describes hq u 2 y)
    (hp : Profile (reduce q ∘ u)) (d : ℕ) : oddCell q x y d = half u d := by
  have ht : (d : Digit q) = pairDigit hq (↑d) (↑d) :=
    (pairDigit_eq hq).mpr ⟨map_natCast _ _,map_natCast _ _⟩
  rw [oddCell, ← ZMod.val_natCast, ← ZMod.val_natCast, group_count hx hy hp, pick, ← ht]

variable {xs : Slots q}

theorem whole_cell (hu : Complete u) (ha : Listed u xs) {d : ℕ} (hd : d < 5*q) :
    Grid.copies q (xs.map ZMod.val) d = number u d := by
  apply Grid.inventory hu _ hd
  intro i hi
  have hh := List.count_map_of_injective xs _ (ZMod.val_injective q) (↑i)
  rw [ZMod.val_natCast_of_lt hi, ha.count, ZMod.val_natCast_of_lt hi] at hh
  exact hh

omit [NeZero q] in
theorem whole_lt (ha : Listed u xs) (d : ℕ) :
    Grid.copies q (xs.map ZMod.val) d < 2^3 := by
  have he : (xs.map ZMod.val).count (d%q) ≤ (xs.map ZMod.val).length := List.count_le_length
  rw [List.length_map, ha.length] at he
  unfold Grid.copies mark
  split_ifs <;> omega

end Parity

end ConductorDescent.Census24.OddLabels
