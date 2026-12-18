module

public import ConductorDescent.Applications.PentagonProjection
public import ConductorDescent.Applications.PentagonRoll

/-!
# Coding a child by its first half

The index of the retained parent and the first half of the
frame determine a raw code. Counts fit by comparison with the
parent, and exchanging the children preserves the parent index.
-/

public section

namespace ConductorDescent.Pentagon.Grid

open Binary


namespace Stage

variable {s : Stage} {i r x : ℕ} {F : Frame s.q (2*s.k)}

/-- First half of the array, in the order used by the row codes. -/
@[expose]
def front (s : Stage) (F : Frame s.q (2*s.k)) :=
  pack 3 (fun i => F ↑(i/s.alphabet) ↑(i%s.alphabet)) s.cells

/-- The array with its parent index. -/
@[expose]
def encode (s : Stage) (i : ℕ) (F : Frame s.q (2*s.k)) :=
  s.front F + 2^s.span * i

theorem index_position (b : s.Basis) (hi : i < s.cells) :
    ∃ j < s.k, ∃ d < s.alphabet, s.position j d = i := by
  have hp : 0 < s.alphabet := Nat.mul_pos (by decide) b.positive
  refine ⟨i/s.alphabet, (Nat.div_lt_iff_lt_mul hp).mpr hi, i%s.alphabet, Nat.mod_lt _ hp, ?_⟩
  rw [position, Nat.mul_comm, Nat.div_add_mod]

theorem parent_cell (h : Displays r (parent F)) {j d : ℕ} (hj : j < s.k) (hd : d < s.alphabet) :
    cell r (s.position j d) = F j d + F (j+s.k) d := by
  have he := h j hj d hd
  rw [parent, ZMod.val_natCast_of_lt hj] at he
  exact he

private theorem front_bound (b : s.Basis) (h : Displays r (parent F)) (j : ℕ)
    (hj : j < s.cells) : F ↑(j/s.alphabet) ↑(j%s.alphabet) < 2^3 := by
  have hp : 0 < s.alphabet := Nat.mul_pos (by decide) b.positive
  have he := parent_cell h ((Nat.div_lt_iff_lt_mul hp).mpr hj) (Nat.mod_lt j hp)
  exact lt_of_le_of_lt (Nat.le_add_right _ _) (he.symm.trans_lt (cell_small _ _))

theorem front_lt (b : s.Basis) (h : Displays r (parent F)) : s.front F < 2^s.span :=
  pack_lt (by decide : 0 < 3) (front_bound b h)

theorem front_cell (b : s.Basis) (h : Displays r (parent F)) {j d : ℕ} (hj : j < s.k)
    (hd : d < s.alphabet) : cell (s.front F) (s.position j d) = F j d := by
  have hp : 0 < s.alphabet := Nat.zero_lt_of_lt hd
  rw [cell, front, piece_pack (by decide) (front_bound b h) (position_lt hj hd),
    position, Nat.mul_comm j s.alphabet, Nat.mul_add_div hp, Nat.div_eq_of_lt hd, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hd]

theorem index_encode (b : s.Basis) (h : Displays r (parent F)) (hi : i < 2^address) :
    s.index (s.encode i F) = i := second_field (front_lt b h) hi

theorem represents_encode (b : s.Basis) (h : Displays (s.parents.getD i 0) (parent F))
    (hi : i < 2^address) : s.Represents (s.encode i F) F := by
  constructor
  · rwa [source, index_encode b h hi]
  intro j hj d hd
  rw [count, cell, encode, early (front_lt b h) _ (cell_end (position_lt hj hd))]
  exact front_cell b h hj hd

theorem half_parent (b : s.Basis) (F : Frame s.q (2*s.k)) :
    parent (roll s.k F) = parent F := by
  rw [parent_roll b.resolution (Or.inr b.resolution), roll_period]

theorem half_twice (F : Frame s.q (2*s.k)) : roll s.k (roll s.k F) = F := by
  funext j
  rw [roll, roll, add_assoc, ← Nat.cast_add, ← two_mul, ZMod.natCast_self, add_zero]

theorem Represents.other_eq (h : s.Represents x F) (b : s.Basis) :
    s.other x = s.front (roll s.k F) := by
  have hs : Displays (s.source x) (parent (roll s.k F)) := by
    rw [half_parent b]
    exact h.combined
  rw [other, ← pack_piece (n := s.cells) (w := 3) (by decide) (front_lt b hs)]
  apply pack_congr
  intro a ha
  obtain ⟨j, hj, d, hd, rfl⟩ := index_position b ha
  rw [h.last hj hd]
  exact (front_cell b hs hj hd).symm

end Stage

end ConductorDescent.Pentagon.Grid
