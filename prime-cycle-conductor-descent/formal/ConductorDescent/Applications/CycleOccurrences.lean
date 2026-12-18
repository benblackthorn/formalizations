module

import ConductorDescent.Interval.Realization
public import ConductorDescent.Statements.Cycles
import ConductorDescent.Boundary.Roots

/-!
# Counting fifth-power labels

Within a given pentagon each of the five letters occurs once.
Thus there are five times as many occurrences of a label as of
any one of its fifth roots.
-/

public section

namespace ConductorDescent

variable {ι : Type*} [Fintype ι] {r : ℕ} {W : ι → ℂ}

/-- The count of a letter as an indicator sum. -/
theorem occurrences_sum (W : ι → ℂ) (a : ℂ) :
    occurrences W a = ∑ i, if W i = a then 1 else 0 := by
  rw [occurrences, Finset.card_filter]

private theorem count_single {k : ℕ} [Fintype ↥(roots k)] {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    (∑ u : ↥(roots k), if c * (u : ℂ) = z then 1 else 0 : ℕ) =
      if c ^ k = z ^ k then 1 else 0 := by
  by_cases he : c ^ k = z ^ k
  · have hn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    have hz : (z / c) ^ k = 1 := by rw [div_pow, ← he, div_self (pow_ne_zero _ hn)]
    let u₀ : ↥(roots k) := ⟨z / c, hz⟩
    have hu (u : ↥(roots k)) : c * (u : ℂ) = z ↔ u = u₀ := by
      rw [mul_comm, ← eq_div_iff hn, Subtype.ext_iff]
    simp only [hu, Fintype.sum_ite_eq', ite_eq_left he]
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun u _ => ite_eq_right ?_
    intro h
    apply he
    rw [← h, mul_pow, show (u : ℂ) ^ k = 1 from u.property, mul_one]

/-- In a partition into pentagons the label count equals five times
the count of any one letter over that label. -/
theorem label_multiplicity (h : SplitsIntoCycles r 5 W) (z : ℂ) :
    occurrences (fun i => W i ^ 5) (z ^ 5) = 5 * occurrences W z := by
  obtain ⟨a, ha, e, he⟩ := h
  obtain ⟨b, _⟩ := Interval.index_roots (Boundary.root_primitive 5 (by decide))
  let _ : Fintype ↥(roots 5) := Fintype.ofEquiv (Fin 5) b
  rw [occurrences_sum, occurrences_sum, ← e.sum_comp, ← e.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv (u : ↥(roots 5)) : W (e (i, u)) ^ 5 = a i ^ 5 := by
    rw [he, mul_pow, show (u : ℂ) ^ 5 = 1 from u.property, mul_one]
  simp_rw [hv, he]
  rw [count_single (ha i), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Fintype.card_congr b, Fintype.card_fin]

/-- Counts agree for every two letters with the same fifth power. -/
theorem same_fifth_count (h : SplitsIntoCycles r 5 W) {z w : ℂ} (he : z ^ 5 = w ^ 5) :
    occurrences W z = occurrences W w := by
  apply Nat.mul_left_cancel (show 0 < 5 by decide)
  rw [← label_multiplicity h, ← label_multiplicity h, he]

end ConductorDescent
