module

public import ConductorDescent.Interval.StrictLag
public import ConductorDescent.Interval.StrictCrossings

/-!
# The large block test

Use the actual number of surviving sites to force a long
cycle. The resulting bound on crossings is independent
of the second row.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q r c : ℕ} {G : Type u} [Group G] [Fintype G]
    {A B : G → ℂ} {L : List ℕ} {t : G}

theorem Double.present (h : Double k q r A) (hk : k ≠ 0) (row : IsRow k A)
    (pack : Packing k (rowBag (correctedList A B t)) L)
    (many : Fintype.card G + L.length < 2 * r) : r ∈ L := by
  obtain ⟨S, T, _, _, right, _, size, _⟩ := h.blocks hk
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by have := h.right.two_le; omega)
  have large : T.card ≤ powerCount r (A x ^ r) (rowBag A) := by
    rw [powerCount_row, ← card_filter]
    exact card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _, right.2 y hy x hx⟩
  have bound := overlap_bound hk row r (A x ^ r) t
  obtain ⟨u, mem, d⟩ := pack.force (m := r) (b := 1) hk (by rw [corrected_count]; omega)
  rwa [← (Nat.prime_dvd_prime_iff_eq (pack.part mem).1 h.right).mp d]

theorem Double.capacity (h : Double k q r A) (ko : Odd k) (least : 7 = k.minFac)
    (hi : Fintype.card G ≤ 26) (pair : (A, B) ∈ legendrePairs k G) (diff : q ≠ r)
    (bound : ∀ t : G, t ≠ 1 → ∀ L, Packing k (rowBag (correctedList A B t)) L →
      L.sum = 2 * (Fintype.card G + 1) → L.length ≤ c) :
    (q - 1) * r ≤ (Fintype.card G - 1) * c ∧
      (q + r + 1 = Fintype.card G → q * r ≤ (Fintype.card G - 1) * c) := by
  apply h.bound ko.pos.ne' pair.1 diff
  intro t ne
  obtain ⟨L, pack, size⟩ := lag_packing ko least hi pair ne
  exact ⟨L, pack, bound t ne L pack size⟩

theorem Double.large (h : Double k q r A) (ko : Odd k) (least : 7 = k.minFac)
    (hi : Fintype.card G ≤ 25) (pair : (A, B) ∈ legendrePairs k G)
    (big : 17 ≤ r) (diff : q ≠ r) (extra : 2 * (Fintype.card G + 1) < 35 + r) :
    (q - 1) * r ≤ (Fintype.card G - 1) * 4 := by
  refine (h.capacity ko least (by omega) pair diff ?_).1
  intro t _ L pack size
  obtain ⟨le, _, gap⟩ := six ko least pack (by omega) size
  have mem := h.present ko.pos.ne' pair.1 pack (by omega)
  have := (pack.reserve ko least).2.2 _ mem
  omega

end ConductorDescent.Interval.Strict
