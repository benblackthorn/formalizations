module

public import ConductorDescent.Interval.LastSparse
public import ConductorDescent.Interval.LastBatches
import ConductorDescent.Interval.AssemblyBags

/-!
# Four batches cannot give few agreements

The corrections ensure that the support contains one.
The resulting cap of three on nonidentity labels forces
at least twelve agreements. The batch lengths then push
the lower bound up to twenty-two.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {d e : ℂ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ} {t : G}

private theorem few {X : Multiset ℂ} (h : Thin X) : (X.map (· ^ 143)).toFinset.card ≤ 4 := by
  obtain ⟨Y, Z, y, z, eq⟩ := h
  rw [eq, Multiset.toFinset_add, Multiset.toFinset_nsmul _ _ (by decide),
    Multiset.toFinset_nsmul _ _ (by decide)]
  exact (card_union_le _ _).trans ((Nat.add_le_add (Multiset.toFinset_card_le Y)
    (Multiset.toFinset_card_le Z)).trans (by omega))

theorem Thin.lower (h : Thin (rowBag (correctedList A B t))) (n : Fintype.card G = 24)
    (l : Half A d 2) (r : Half B e 2) : 22 ≤ hits A B t 1 := by
  let X := rowBag (correctedList A B t)
  let D := (X.map (· ^ 143)).toFinset.erase 1
  have unit : (1 : ℂ) ∈ (X.map (· ^ 143)).toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply Multiset.count_pos.mp
    change 0 < powerCount 143 1 (rowBag (correctedList A B t))
    rw [hits_one]
    omega
  have bound : D.card ≤ 3 := by
    unfold D
    rw [card_erase_of_mem unit]
    exact Nat.sub_le_sub_right (few h) 1
  have omit_one : 1 ∉ D := notMem_erase _ _
  have cover (z) (hz : z ∈ products t A + products t B) (ne : z ^ 143 ≠ 1) :
      z ^ 143 ∈ D := by
    apply mem_erase.mpr
    refine ⟨ne, Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ ?_)⟩
    unfold X
    rw [Assembly.corrected]
    exact Multiset.mem_add.mpr (.inl hz)
  have a := l.sparse t D bound omit_one (fun z hz => cover z (Multiset.mem_add.mpr (.inl hz)))
  have b := r.sparse t D bound omit_one (fun z hz => cover z (Multiset.mem_add.mpr (.inr hz)))
  have := l.large
  have := r.large
  have low : 12 ≤ hits A B t 1 := by unfold hits; omega
  obtain ⟨Y, Z, y, z, eq⟩ := h
  have count := hits_one A B t
  rw [powerCount, eq, Multiset.count_add, Multiset.count_nsmul, Multiset.count_nsmul] at count
  have := Multiset.count_le_card 1 Y
  have := Multiset.count_le_card 1 Z
  rcases show Y.count 1 = 0 ∨ Y.count 1 = 1 by omega with a | a <;> omega

end ConductorDescent.Interval.Last
