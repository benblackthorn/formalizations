module

public import ConductorDescent.Applications.CycleSlots
import ConductorDescent.Applications.CycleOccurrences

/-!
# Divisibility of physical bins

For a nonidentity label neither correction contributes at a nonzero
lag. The lag zero has only the identity label.
-/

public section

namespace ConductorDescent

variable {G : Type*} [Group G] [Fintype G] {r L : ℕ} {A B : G → ℂ}

private theorem diagonal_bin (h : ∀ x, ‖A x‖ = 1) {z : ℂ} (hz : z ≠ 1) :
    occurrences (fun x => (A x * star (A (x * 1))) ^ L) z = 0 := by
  simp only [occurrences_sum, mul_one, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, h, one_pow, Complex.ofReal_one, ite_eq_right (Ne.symm hz),
    Finset.sum_const_zero]

theorem physical_bins (hp : SplitPair r A B) (hl : 5 ∣ L) (t : G)
    {z : ℂ} (hz : z ≠ 1) :
    5 ∣ occurrences (fun x => (A x * star (A (x * t))) ^ L) z +
      occurrences (fun x => (B x * star (B (x * t))) ^ L) z := by
  by_cases ht : t = 1
  · rw [ht, diagonal_bin hp.1 hz, diagonal_bin hp.2.1 hz, add_zero]
    exact dvd_zero _
  have he := slot_count (hp.2.2.2.2 t ht) hl z
  rw [occurrences_sum, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at he
  rw [occurrences_sum, occurrences_sum]
  simpa only [correctedList, Sum.elim_inl, Sum.elim_inr, completedRow,
    Option.elim_none, Option.elim_some, one_pow, ite_eq_right (Ne.symm hz), zero_add] using! he

end ConductorDescent
