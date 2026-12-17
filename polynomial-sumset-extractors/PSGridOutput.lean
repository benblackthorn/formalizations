module

public import PolynomialSums
import PSEvalProofs
import PSFourier
import PSParityProofs
import PSRare

/-! Simultaneous parity tests and joint extraction for masked polynomial sums. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- Testing each nonzero parity at failure exponent `m + t` leaves exponent `t`
for the whole output, including both joint distance bounds. -/
theorem grid_output_of_extraction : GridExtraction → GridOutput := by
  rintro ⟨C, hC, extract⟩
  refine ⟨C, hC, ?_⟩
  intro j D n k b m t w s hj hjD hk hkn hb hw hs hsize hn hr ht g
  let mask (a : V m) (x y : V n) := ∑ i, a i * g x y i
  have tail := rare_exists_parity (b := t)
    (fun a (f : Coeff n D) => ¬ RobustSumTest k b (2 * s * k) (mask a) f)
    (fun a _ => extract j D n k b (m + t) w s hj hjD hk hkn hb hw hs hsize hn hr ht (mask a))
  refine rare_of_imp tail ?_ le_rfl
  intro f hfail
  by_contra hgood
  apply hfail
  have robust (a : V m) (ha : a ≠ 0) :
      RobustSumTest k b (2 * s * k) (mask a) (∑ i, a i • f i) := by
    by_contra bad
    exact hgood ⟨a, ha, bad⟩
  refine ⟨robust, ?_⟩
  intro p q hp hq H hH L row col
  apply jointTV_of_parity_bias eval_sum_smul p q f (fun x y i => g x y i + H x y i) L row col
  intro a ha
  obtain ⟨U, W, hUW⟩ := hH a ha
  simp only [mul_add, Finset.sum_add_distrib, hUW]
  exact (robust a ha U W).1 p q hp hq

end PolynomialSums
