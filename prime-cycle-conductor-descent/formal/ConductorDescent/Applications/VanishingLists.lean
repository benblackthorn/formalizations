module

public import ConductorDescent.Statements.Cycles
import ConductorDescent.Boundary.Roots

/-!
# Vanishing rows and lists

Completing a normalized row or correcting a nonidentity lag gives a vanishing
sum over the original alphabet. The lag uses right multiplication throughout.
-/

public section

namespace ConductorDescent

/-- Appending the letter one preserves membership in the root alphabet. -/
theorem completed_alphabet {ι : Type*} {m : ℕ} {W : ι → ℂ} (hw : IsRow m W) :
    IsRow m (completedRow W) := by
  rintro (_ | x)
  · exact one_pow m
  · exact hw x

/-- The completed row of a normalized word sums to zero. -/
theorem completed_sum {ι : Type*} [Fintype ι] {W : ι → ℂ} (hs : rowSum W = -1) :
    ∑ x, completedRow W x = 0 := by
  rw [Fintype.sum_option]
  change 1 + rowSum W = 0
  rw [hs, add_neg_cancel]

private theorem product_alphabet {G : Type*} [Group G] {m : ℕ} {W : G → ℂ}
    (hw : IsRow m W) (t : G) : IsRow m (fun x => W x * star (W (x * t))) := by
  exact fun x => Boundary.letter_product_star (hw x) (hw (x * t))

variable {G : Type*} [Group G] [Fintype G] {m : ℕ} {A B : G → ℂ}

/-- The corrected list uses the original alphabet at every lag. -/
theorem corrected_alphabet (h : (A, B) ∈ legendrePairs m G) (t : G) :
    IsRow m (correctedList A B t) := by
  rintro (x | y)
  · exact completed_alphabet (product_alphabet h.1 t) x
  · exact completed_alphabet (product_alphabet h.2.1 t) y

/-- The two added ones cancel the nonidentity lag sum. -/
theorem corrected_sum (h : (A, B) ∈ legendrePairs m G) {t : G} (ht : t ≠ 1) :
    ∑ x, correctedList A B t x = 0 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_option]
  change 1 + autocorrelation A t + (1 + autocorrelation B t) = 0
  rw [add_add_add_comm, h.2.2 t ht, one_add_one_eq_two, add_neg_cancel]

end ConductorDescent
