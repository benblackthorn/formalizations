module

public import RFCircuitDeletion
public import RFCircuitFlat
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (D : Circuit I E)

theorem Circuit.solution_shift {u v : E} (h : D.common u) (hv : D.solves v) (t : ℂ) :
    D.solves (v + t • u) := by
  intro i hi
  rw [map_add, map_smul, h i hi, smul_zero, add_zero, hv i hi]

theorem Circuit.normal_shift {u : E} (hu : u ≠ 0) (h : D.common u) (v : E) (t : ℂ) :
    D.normal u (v + t • u) = D.normal u v := by
  have hs : ∑ j ∈ D.Rᶜ, D.w j * t = 0 := by
    rw [← Finset.sum_mul, D.outside_balance, zero_mul]
  unfold normal
  conv_rhs => rw [← add_zero (∑ j ∈ D.Rᶜ, D.w j * (D.ell j v / D.ell j u)), ← hs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hn : D.ell j u ≠ 0 := mt (D.incident hu h j).mp (Finset.mem_compl.mp hj)
  rw [map_add, map_smul, smul_eq_mul, add_div, mul_div_cancel_right₀ _ hn, mul_add]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit
