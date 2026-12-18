module

public import ConductorDescent.SmallNorm.IndexedBlocks
public import ConductorDescent.SmallNorm.PrimeChanges

/-!
# Counting changes of block

In a complete partition into two triangles and one pentagon
each ordered pair of blocks accounts for the product of their
sizes over all shifts. In particular one nonidentity shift must
omit the direction from the first triangle to the second.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven

open Boundary Finset

universe u

variable {G : Type u} [Fintype G] {A : G → ℂ} {a : Fin 3 → ℂ}

/-- The lengths of the three blocks in the vanishing row. -/
@[expose]
def lengths : Fin 3 → ℕ := ![3, 3, 5]

/-- The sites assigned to a block. -/
@[expose]
def sites (L : IndexedBlocks 15 A lengths a) (i : Fin 3) : Finset G :=
  univ.filter fun x => L.site x = i

theorem sites_count (size : Fintype.card G = 11) (L : IndexedBlocks 15 A lengths a)
    (i : Fin 3) : (sites L i).card = lengths i := by
  have le (j) : (sites L j).card ≤ lengths j := by
    let Y := cycleBag (lengths j) (a j)
    have sub : (sites L j).image A ⊆ Y.toFinset := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact Multiset.mem_toFinset.mpr
        (cycle_mem (L.prime _) (L.nz _) (L.fixed _ _ (mem_filter.mp hx).2))
    have bound := (card_le_card sub).trans (Multiset.toFinset_card_le Y)
    have inj : Set.InjOn A (sites L j) := (L.block j).inj
    rw [card_image_of_injOn inj, show Y.card = _ from card_cycleBag _ _] at bound
    exact bound
  have eq : ∑ j, (sites L j).card = ∑ j, lengths j := by
    simp only [sites, card_filter, sum_comm (γ := Fin 3), sum_ite_eq, mem_univ, ite_true,
      sum_const, card_univ, smul_eq_mul, mul_one, size]
    decide
  exact (sum_eq_sum_iff_of_le (fun j _ => le j)).mp eq i (mem_univ _)

variable [Group G]

/-- The starting sites of one directed type at a shift. -/
@[expose]
def edges (L : IndexedBlocks 15 A lengths a) (t : G) (i j : Fin 3) : Finset G :=
  univ.filter fun x => L.site x = i ∧ L.site (x * t) = j

theorem edge_total (size : Fintype.card G = 11) (L : IndexedBlocks 15 A lengths a)
    (i j : Fin 3) : ∑ t, (edges L t i j).card = lengths i * lengths j := by
  simp only [edges, card_filter]
  rw [sum_comm, ← sites_count size L i, sites, card_filter, sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases mem : L.site x = i
  · simp only [mem, true_and, ite_true, one_mul]
    rw [← sites_count size L j, sites, card_filter]
    exact Equiv.sum_comp (Equiv.mulLeft x) (fun y => if L.site y = j then 1 else 0)
  simp [mem]

theorem missing_direction (size : Fintype.card G = 11) (L : IndexedBlocks 15 A lengths a) :
    ∃ t : G, t ≠ 1 ∧ (edges L t 0 1).card = 0 ∧
      ∃ i : Fin 3, i ≠ 2 ∧ 0 < (edges L t 2 i).card := by
  classical
  obtain ⟨t, ne, none⟩ : ∃ t : G, t ≠ 1 ∧ (edges L t 0 1).card = 0 := by
    by_contra! h
    have le : ∑ t : G, (if t ≠ 1 then 1 else 0) ≤ ∑ t, (edges L t 0 1).card := by
      apply sum_le_sum
      intro t _
      split
      · exact Nat.one_le_iff_ne_zero.mpr (h _ ‹_›)
      exact Nat.zero_le _
    rw [← card_filter, edge_total size L] at le
    have eq : univ.filter (fun t : G => t ≠ 1) = univ.erase 1 := by ext; simp
    rw [eq, card_erase_of_mem (mem_univ _), card_univ, size] at le
    exact (by decide : ¬ 11 - 1 ≤ lengths 0 * lengths 1) le
  refine ⟨t, ne, none, ?_⟩
  by_contra! bad
  have closed (x) (hx : x ∈ sites L 2) : x * t ∈ sites L 2 := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra miss
    have pos : 0 < (edges L t 2 (L.site (x * t))).card := card_pos.mpr
      ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2, rfl⟩⟩
    exact (bad _ miss).not_gt pos
  have dv := stable_card _ closed
  rw [full_order (by rw [size]; decide) ne, size, sites_count size L] at dv
  exact (by decide : ¬ 11 ∣ lengths 2) dv

end ConductorDescent.SmallNorm.Time.Eleven
