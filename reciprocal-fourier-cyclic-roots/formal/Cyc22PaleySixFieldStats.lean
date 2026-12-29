module

public import Cyc22PaleySixFieldLabels

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem row_data (r : RowLabel) :
    (rowMask r).card = 6 ∧ majority (rowMask r) = 3 ∧ doubles (rowMask r) = 0 := by
  obtain ⟨he,ho,hu⟩ := row_sizes r.1 (step_ne r.2)
  have hs := key_sizes (rowMask r)
  rw [rowMask,pack_even,pack_odd,hu,pack_size,he,ho] at hs
  rw [← key_majority,rowMask,pack_even,pack_odd,pack_size,he,ho]
  omega

theorem col_data (s : ColLabel) :
    (colMask s).card = 7 ∧ majority (colMask s) = 5 ∧ doubles (colMask s) = 2 := by
  rcases s with ⟨z,i,b⟩
  have he := long_size z (four_ray_ne i)
  have ho := short_size z i
  have hu := contained z (fourRay i)
  rw [← key_majority,← key_inter]
  cases b
  all_goals
    simp only [colMask,pack_size,pack_even,pack_odd,
      Finset.inter_eq_left.mpr hu,Finset.inter_eq_right.mpr hu,he,ho]; decide

theorem labels_fit (r : RowLabel) (s : ColLabel) : Fits (rowMask r,colMask s) := by
  obtain ⟨_,ha,hb⟩ := row_data r
  obtain ⟨hc,hd,he⟩ := col_data s
  change majority (rowMask r) + doubles (colMask s) ≤ (colMask s).card ∧
    doubles (rowMask r) + majority (colMask s) ≤ (colMask s).card
  omega

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
