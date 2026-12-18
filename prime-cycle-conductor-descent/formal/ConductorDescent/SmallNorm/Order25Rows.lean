module

public import ConductorDescent.SmallNorm.UniqueEdge
public import ConductorDescent.SmallNorm.SevenPartitions

/-!
# Block sizes and exceptional edges at order twenty-five

The first row has three blocks. In the companion the three- or
four-set forms one more block for the exponent seventy-seven.
A short check of endpoint sizes marks which directed rectangles
could escape the divisibility or size test.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)} {Y : Multiset ℂ}

/-- The two seven-blocks and the eleven-block of the vanishing row. -/
@[expose]
def widths25 : Fin 3 → ℕ := ![7, 7, 11]

/-- The exceptional edges are those for which the count test gives
no contradiction, including any with both endpoints larger than seven. -/
@[expose]
def exceptions25 (v : Fin r → ℕ) (q : ℕ) : Finset (Edge 3 r) :=
  (edges 3 r).filter fun e =>
    let z := edgeSizes widths25 v e
    ¬ ((z.1 ≤ 7 ∨ z.2 ≤ 7) ∧ (q = 13 → ¬ 3 ∣ z.1 * z.2) ∧ (17 ≤ q → 48 < z.1 * z.2))

/-- For each possible outside length there are too few exceptional
edges to account for all labels without a useful singleton. -/
@[expose]
def EdgeBounds25 (v : Fin r → ℕ) : Prop :=
  (edges 3 r).card ≤ 18 ∧ ∀ q : ℕ, q = 13 ∨ q = 17 ∨ q = 19 →
    (edges 3 r).card + (exceptions25 v q).card < 2 * (q - 1)

private theorem bounds_three : EdgeBounds25 ![3, 11, 11] := by
  refine ⟨by decide, ?_⟩
  rintro _ (rfl | rfl | rfl) <;> decide

private theorem bounds_four : EdgeBounds25 ![4, 7, 7, 7] := by
  refine ⟨by decide, ?_⟩
  rintro _ (rfl | rfl | rfl) <;> decide

/-- Realize the three blocks of the first row on the group. -/
theorem first25 (h : Three k 7 7 11 (rowBag A)) : Nonempty (PowerPartition 77 A widths25) := by
  obtain ⟨_, a, _, Y, ⟨_, _, b, _, c, _, tail⟩, eq⟩ := h
  apply power_partition ![a ^ 77, b ^ 77, c ^ 77]
  rw [eq, tail, Multiset.map_add, Multiset.map_add, cycle_repeat (by decide) (by decide),
    cycle_repeat (by decide) (by decide), cycle_repeat (by decide) (by decide)]
  simp [widths25, Fin.sum_univ_succ]

private theorem three_blocks (size : S.card = 3) (tail : Two k 11 11 Y)
    (eq : rowBag B = seventhBag S + Y) :
    Nonempty (PowerPartition 77 B ![3, 11, 11]) := by
  obtain ⟨_, _, b, _, c, _, form⟩ := tail
  apply power_partition ![1, b ^ 77, c ^ 77]
  rw [eq, form, Multiset.map_add, Multiset.map_add, seventh_repeat (by decide), size,
    cycle_repeat (by decide) (by decide), cycle_repeat (by decide) (by decide)]
  simp [Fin.sum_univ_succ]

private theorem four_blocks (size : S.card = 4) (tail : Three k 7 7 7 Y)
    (eq : rowBag B = seventhBag S + Y) :
    Nonempty (PowerPartition 77 B ![4, 7, 7, 7]) := by
  obtain ⟨_, a, _, Z, ⟨_, _, b, _, c, _, rem⟩, form⟩ := tail
  apply power_partition ![1, a ^ 77, b ^ 77, c ^ 77]
  rw [eq, form, rem, Multiset.map_add, Multiset.map_add, Multiset.map_add,
    seventh_repeat (by decide), size, cycle_repeat (by decide) (by decide),
    cycle_repeat (by decide) (by decide), cycle_repeat (by decide) (by decide)]
  simp [Fin.sum_univ_succ]

/-- Both companion choices obey the edge bounds. -/
theorem second25 (n : Fintype.card G = 25) (part : SeventhPart S) (rest : SevenRest k Y)
    (eq : rowBag B = seventhBag S + Y) :
    ∃ r : ℕ, ∃ v : Fin r → ℕ, EdgeBounds25 v ∧ Nonempty (PowerPartition 77 B v) := by
  have len := congrArg Multiset.card eq
  rw [card_rowBag, n, Multiset.card_add, seventh_card] at len
  have cases := part.size
  rcases rest with h | h | h | h | h
  · omega
  · omega
  · exact ⟨4, _, bounds_four, four_blocks (by omega) h.2 eq⟩
  · exact ⟨3, _, bounds_three, three_blocks (by omega) h.2 eq⟩
  omega

end ConductorDescent.SmallNorm
