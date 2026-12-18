module

public import ConductorDescent.Applications.MomentBalance
import ConductorDescent.Applications.CycleOccurrences
import Mathlib.Analysis.Complex.Basic

/-!
# Identity counts in a completed lag

Fifth powers merge five equally frequent colors in the completed
lag. Removing its two corrections leaves a difference of eight in
the identity bin. At the identity lag all products are one.
-/

public section

namespace ConductorDescent

/-- The label word of a physical row. -/
@[expose]
def fifthWord (W : CyclicTime 24 → ℂ) : CyclicTime 24 → ℂ := fun i => W i ^ 5

variable {A B : CyclicTime 24 → ℂ}

theorem label_products (W : CyclicTime 24 → ℂ) (t : CyclicTime 24) (z : ℂ) :
    occurrences (fun i => (W i * star (W (i * t))) ^ 5) z =
      productCount (fifthWord W) t z := by
  simp only [productCount, fifthWord, mul_pow, star_pow]

private theorem identity_lag (W : CyclicTime 24 → ℂ) (hw : ∀ i, ‖W i‖ = 1) :
    productCount W 1 1 = 24 := by
  simp only [productCount, occurrences_sum, mul_one, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one, ite_true, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, CyclicTime, Fintype.card_multiplicative, ZMod.card]

theorem unit_fifth {W : CyclicTime 24 → ℂ} (hw : ∀ i, ‖W i‖ = 1) (i : CyclicTime 24) :
    ‖fifthWord W i‖ = 1 := by rw [fifthWord, norm_pow, hw, one_pow]

private theorem corrected_ones (A B : CyclicTime 24 → ℂ) (t : CyclicTime 24) :
    occurrences (correctedList A B t) 1 = 1 + productCount A t 1 + (1 + productCount B t 1) := by
  rw [occurrences_sum, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr,
    Option.elim_none, Option.elim_some, ite_true, productCount, occurrences_sum]
  rfl

private theorem corrected_labels (A B : CyclicTime 24 → ℂ) (t : CyclicTime 24) :
    occurrences (fun i => correctedList A B t i ^ 5) 1 =
      1 + productCount (fifthWord A) t 1 + (1 + productCount (fifthWord B) t 1) := by
  rw [occurrences_sum, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
    Option.elim_some, one_pow, ite_true, productCount, occurrences_sum, fifthWord, mul_pow,
    star_pow]

theorem identity_balance (hp : SplitPair 5 A B) (t : CyclicTime 24) :
    5 * ((productCount A t 1 : ℤ) + productCount B t 1) -
      (productCount (fifthWord A) t 1 + (productCount (fifthWord B) t 1 : ℤ)) =
      (if t = 1 then 200 else 0) - 8 := by
  by_cases ht : t = 1
  · rw [ht, ite_eq_left rfl, identity_lag A hp.1, identity_lag B hp.2.1,
      identity_lag _ (unit_fifth hp.1), identity_lag _ (unit_fifth hp.2.1)]
    norm_num
  have he := label_multiplicity (hp.2.2.2.2 t ht) 1
  rw [one_pow, corrected_labels, corrected_ones] at he
  rw [ite_eq_right ht]
  omega

end ConductorDescent
