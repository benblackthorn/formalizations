module

public import Cyc22PhysicalProjectiveFormSeparation
public import Mathlib.Data.Fintype.BigOperators

public section

/-! Simple-essential data and signed weight identities for the literal C22 decone. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

theorem c22PhysicalProjective_weight_ne_zero (q : C22ProjectiveRoot) (i : FourierTag22) :
    (c22PhysicalProjectiveDecone q).weight i ≠ 0 := by
  cases i <;> simp [c22PhysicalProjectiveDecone, c22PhysicalWeight]

theorem c22PhysicalProjective_weight_sum_zero (q : C22ProjectiveRoot) :
    (∑ i : FourierTag22, (c22PhysicalProjectiveDecone q).weight i) = 0 := by
  change (∑ i : Sum (Fin 22) (Fin 22), c22PhysicalWeight i) = 0
  rw [Fintype.sum_sum_type]
  simp [c22PhysicalWeight, Finset.sum_const]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
