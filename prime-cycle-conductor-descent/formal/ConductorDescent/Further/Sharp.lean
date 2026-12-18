module

public import ConductorDescent.Further.DoublingInverse
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Positivity

/-!
# Attaining the odd comparison bound

The final two comparisons have determinant m² + (m−1)². With only two
slots, use the variant with x = −y in the second equation to ensure a
cross comparison. The same variant at four slots has determinant 19.
-/

public section

namespace ConductorDescent

namespace Further.Doubling

variable {d n : ℕ} (e : Fin n ≃ Index d)

/-- Positivity and minimality of the multiplier in the integer cokernel. -/
theorem exponent (short : Bool) :
    IsSmithExponent (matrix short e) (determinant d short) := by
  have pos : 0 < determinant d short := by unfold determinant; positivity
  refine ⟨pos, fun y _ => scaled_image y, fun r hr kill => Nat.le_of_dvd hr ?_⟩
  exact_mod_cast determinant_dvd pos kill

theorem cross (short : Bool) (nonzero : d = 0 → short = true) :
    HasCross (matrix short e) := by
  by_cases h : d = 0
  · refine ⟨e.symm (.inl true), ?_⟩
    simp [matrix, system, nonzero h, slot, Fin.ext_iff]
  refine ⟨e.symm (.inl false), ?_⟩
  simp [matrix, system, slot, Fin.ext_iff, h]

/-- Give the comparisons any fixed numbering. -/
theorem example_of_size (d : ℕ) (short : Bool) (nonzero : d = 0 → short = true) :
    ∃ (n : ℕ) (M : Comparisons (d + 2) n),
      HasCross M ∧ IsSmithExponent M (determinant d short) := by
  let e := (Fintype.equivFin (Index d)).symm
  exact ⟨_, _, cross e short nonzero, exponent e short⟩

/-- The second construction at four slots attains the prime 19. -/
theorem nineteen :
    ∃ (n : ℕ) (M : Comparisons 4 n), HasCross M ∧ IsSmithExponent M 19 :=
  example_of_size 2 true (fun _ => rfl)

end Further.Doubling

open Further.Doubling

/-- Sharpness for abstract comparisons. There is no claim here of a
Legendre pair realizing a given set of comparisons. -/
theorem sharp_comparison_bound :
  ∀ (h : ℕ) [NeZero h], 2 ≤ h →
    ∃ (n : ℕ) (M : Comparisons h n), HasCross M ∧ IsSmithExponent M (comparisonBound h) := by
  intro h hz lo
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' lo
  have eq : comparisonBound (d + 2) = determinant d (decide (d = 0)) := by
    by_cases hd : d = 0
    · subst d
      rfl
    simp [comparisonBound, lo, determinant, coefficient, hd, sq]
  rw [eq]
  exact example_of_size d _ (by simp)

end ConductorDescent
