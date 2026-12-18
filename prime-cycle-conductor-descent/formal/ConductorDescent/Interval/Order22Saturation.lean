module

public import ConductorDescent.Interval.Order22Budget
import ConductorDescent.Interval.Order22Profile

/-!
# Equality in the edge budget

Ten nonidentity labels consume the full budget of sixty.
Every directed edge therefore contributes to such a label,
and each label has exactly two full edges or exactly three
singleton edges.
-/

public section

namespace ConductorDescent.Interval.Order22

universe u v

open Boundary Finset Time Strict
open scoped Classical

open SmallNorm

/-- Equality in both counts of directed ratios. -/
structure Saturated (f : Edge 4 4 → ℂ) : Prop where
  nontrivial : ∀ e ∈ edges 4 4, f e ≠ 1
  pairs : ∀ z, freq f inner z = 0 ∨ freq f inner z = 2
  threes : ∀ z, freq f outer z = 0 ∨ freq f outer z = 3

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {f : Edge 4 4 → ℂ} {P : Finset ℂ} {E : Finset (Edge 4 4)}

private theorem total (f : Edge 4 4 → ℂ) (P : Finset ℂ) (E : Finset (Edge 4 4)) :
    ∑ z ∈ P, freq f E z = (E.filter fun e => f e ∈ P).card := by
  simp only [freq, card_filter]
  rw [sum_comm]
  simp only [sum_ite_eq]

private theorem exact_cover (h : ∑ z ∈ P, freq f E z = E.card) :
    (∀ e ∈ E, f e ∈ P) ∧ ∀ z ∉ P, freq f E z = 0 := by
  rw [total] at h
  have eq := eq_of_subset_of_card_le (filter_subset _ _) h.ge
  have hit : ∀ e ∈ E, f e ∈ P := fun e he => (mem_filter.mp (eq.symm ▸ he :
    e ∈ E.filter fun e => f e ∈ P)).2
  refine ⟨hit, fun z hz => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
  intro e he
  obtain ⟨mem, rfl⟩ := mem_filter.mp he
  exact hz (hit e mem)

private theorem saturation (nonzero : (1 : ℂ) ∉ P) (many : 10 ≤ P.card)
    (bound : ∀ z ∈ P, 6 ≤ 3 * freq f inner z + 2 * freq f outer z) : Saturated f := by
  have a : inner.card = 12 := by decide
  have b : outer.card = 12 := by decide
  have l : ∑ z ∈ P, freq f inner z ≤ 12 := by rw [total, ← a]; exact card_filter_le _ _
  have r : ∑ z ∈ P, freq f outer z ≤ 12 := by rw [total, ← b]; exact card_filter_le _ _
  have lower := sum_le_sum bound
  have upper := lower
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at upper
  have eq := (sum_eq_sum_iff_of_le bound).mp (lower.antisymm (by
    rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum]
    omega))
  obtain ⟨first, outside⟩ := exact_cover (f := f) (P := P) (E := inner) (by omega)
  obtain ⟨second, beyond⟩ := exact_cover (f := f) (P := P) (E := outer) (by omega)
  constructor
  · intro e he same
    have all : f e ∈ P := by
      by_cases hit : e ∈ inner
      · exact first _ hit
      exact second _ (mem_sdiff.mpr ⟨he, hit⟩)
    exact nonzero (same ▸ all)
  · intro z
    by_cases inside : z ∈ P
    · have := eq z inside
      omega
    exact .inl (outside _ inside)
  intro z
  by_cases inside : z ∈ P
  · have := eq z inside
    omega
  exact .inl (beyond _ inside)

theorem saturated (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 22)
    (pair : (A, B) ∈ legendrePairs k G) (l : Strict.Triple k 7 A) (r : Strict.Triple k 7 B)
    (U : Table A) (V : Table B) : Saturated (edgeRatio U V) := by
  obtain ⟨T, size, all⟩ := profile ko least n pair l r
  apply saturation (P := T.erase 1) (notMem_erase _ _)
  · rw [card_erase_eq_ite]
    split <;> omega
  intro z hz
  obtain ⟨diff, mem⟩ := mem_erase.mp hz
  exact budget ko.pos.ne' n pair U V diff (all z mem)

end ConductorDescent.Interval.Order22
