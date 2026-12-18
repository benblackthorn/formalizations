module

public import ConductorDescent.Statements.Cycles
public import Mathlib.RingTheory.RootsOfUnity.Basic
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Conductors
import ConductorDescent.Boundary.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# What the cycle through the correction contributes

For cycle length greater than two, ratios supply all the unrotated
roots in the marked cycle. Every entry of the original row then
belongs to its ratio group.
-/

public section

namespace ConductorDescent.Further

open Boundary ConductorDescent.Interval

universe u

variable {p h k : ℕ} {G : Type u} {W : G → ℂ}

/-- Multiply the root at the mark by the desired root. The new site
cannot be the mark, since its value is not one. -/
theorem marked_letters (split : SplitsIntoCycles h p (completedRow W)) :
    ∀ z ∈ roots p, z ≠ 1 → ∃ x, W x = z := by
  obtain ⟨c, _, e, block⟩ := split
  obtain ⟨⟨i, w⟩, hw⟩ := e.surjective none
  have mark : c i * w.val = 1 := (block i w).symm.trans (congrArg (completedRow W) hw)
  intro z hz ne
  let v : roots p := ⟨w.val * z, by
    change (w.val * z) ^ p = 1
    rw [mul_pow, w.property, hz, one_mul]⟩
  have actual : completedRow W (e (i, v)) = z := by
    rw [block]
    change c i * (w.val * z) = z
    rw [← mul_assoc, mark, one_mul]
  generalize e (i, v) = site at actual
  cases site with
  | none => exact (ne actual.symm).elim
  | some x => exact ⟨x, actual⟩

/-- Even in a larger alphabet, the prime divides the conductor. -/
theorem prime_dvd_conductor (lo : 2 < p) (split : SplitsIntoCycles h p (completedRow W)) :
    p ∣ rowConductor W := by
  let : NeZero p := ⟨by omega⟩
  have hd := Subgroup.card_dvd_of_le (roots_le_ratios lo (marked_letters split))
  rwa [Complex.card_rootsOfUnity] at hd

/-- The row letters themselves lie in the ratio group. -/
theorem entries_in_ratios (lo : 2 < p) (hk : 0 < k) (row : IsRow k W)
    (split : SplitsIntoCycles h p (completedRow W)) :
    ∀ x, ∃ z : ↥(ratioGroup W), ((z : ℂˣ) : ℂ) = W x := by
  have r := root_primitive p (by omega)
  obtain ⟨y, hy⟩ := marked_letters split _ r.pow_eq_one (r.ne_one (by omega))
  let unit (i : G) := Units.mk0 (W i) (letter_ne_zero hk.ne' (row i))
  have mem : unit y ∈ ratioGroup W := by
    apply roots_le_ratios lo (marked_letters split)
    exact (mem_rootsOfUnity' p _).mpr (show W y ^ p = 1 from hy.symm ▸ r.pow_eq_one)
  intro x
  have ratio : unit x / unit y ∈ ratioGroup W := by
    apply Subgroup.subset_closure
    exact ⟨x, y, letter_ne_zero hk.ne' (row y), Units.val_div_eq_div_val _ _⟩
  have here := Subgroup.mul_mem _ ratio mem
  rw [div_mul_cancel] at here
  exact ⟨⟨unit x, here⟩, rfl⟩

/-- Once the entries lie in the ratio group, its cardinality is the least
alphabet order, in the divisibility sense. -/
theorem row_iff_conductor [NeZero k]
    (ratios : ∀ x, ∃ z : ↥(ratioGroup W), ((z : ℂˣ) : ℂ) = W x) :
    IsRow k W ↔ rowConductor W ∣ k := by
  constructor
  · intro row
    have hd := Subgroup.card_dvd_of_le (ratios_le_roots row)
    rwa [Complex.card_rootsOfUnity] at hd
  intro dvd x
  obtain ⟨z, hz⟩ := ratios x
  rw [← hz]
  apply letter_of_dvd dvd
  change ((z : ℂˣ) : ℂ) ^ Nat.card ↥(ratioGroup W) = 1
  rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, pow_card_eq_one']
  rfl

end ConductorDescent.Further
