module

public import Cyc22SevenActual
public import Cyc22SevenDecode

/-!
# Original signed seven-plus-one rows have no nontrivial relation for the third colour

The zero-singleton direction here uses only the two omitted frequencies.
The nonzero direction is the signed fifth-moment obstruction.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- A dependence using only the seven common-parity rows vanishes on those rows.
No restriction is imposed on column parities. -/
theorem original_majority_zero (q : C22ProjectiveRoot)
    (M : Finset F) (hM : M.card = 7) (row : F → Fin 22) (α : Fin 2)
    (hrow : ∀ x ∈ M, c22ActualSiteParity (row x) = α ∧ c22ActualSiteResidue (row x) = x)
    (col : F → Fin 22) (z d : F) (hd : d ≠ 0)
    (hcol : ∀ r : F, r ≠ 1 → r ≠ -1 → c22ActualSiteResidue (col r) = z+d*r)
    (A : F → ℂ)
    (hdep : ∀ r : F, r ≠ 1 → r ≠ -1 →
      (∑ x ∈ M, A x * q.val ^ ((row x).val * (col r).val)) = 0) :
    ∀ x ∈ M, A x = 0 := by
  apply majority_unique q M hM 0 z d hd A
  intro r hr hs
  let p := (-1 : ℂ) ^ (α.val * (c22ActualSiteParity (col r)).val)
  have hp : p ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  apply mul_left_cancel₀ hp
  rw [mul_zero]
  calc
    _ = ∑ x ∈ M, A x * q.val ^ ((row x).val * (col r).val) := by
      rw [majorityWave, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [original_entry, (hrow x hx).1, (hrow x hx).2, hcol r hr hs, sub_zero]
      exact mul_left_comm p (A x) _
    _ = 0 := hdep r hr hs

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
