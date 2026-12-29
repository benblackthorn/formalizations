module

public import Cyc22IntegralDualMatrix
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Range

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators

noncomputable section

namespace IntegralDual

variable (Z : Keys)

theorem left_sum (r k : Fin Z.card) :
    (∑ x ∈ Z, coeff Z r.val x * (x.val : ℤ) ^ k.val) =
      if r = k then (integral Z).det else 0 := by
  rw [← scaled Z,← Matrix.adjugate_mul,Matrix.mul_apply]
  symm
  refine Finset.sum_bij (fun i _ => site Z i) (fun i _ => site_in Z i)
    (fun _ _ _ _ h => site_injective Z h) ?_ ?_
  · intro x hx
    exact ⟨Z.equivFin ⟨x,hx⟩,Finset.mem_univ _,site_recover Z x hx⟩
  · intro j _
    rw [coeff_site]; rfl

theorem right_sum (i j : Fin Z.card) :
    (∑ r ∈ Finset.range Z.card, ((site Z i).val : ℤ) ^ r * coeff Z r (site Z j)) =
      if i = j then (integral Z).det else 0 := by
  rw [← scaled Z,← Matrix.mul_adjugate,Matrix.mul_apply]
  symm
  refine Finset.sum_bij (fun k _ => k.val) (fun k _ => Finset.mem_range.mpr k.isLt)
    (fun _ _ _ _ h => Fin.ext h) ?_ ?_
  · intro r hr
    exact ⟨⟨r,Finset.mem_range.mp hr⟩,Finset.mem_univ _,rfl⟩
  · intro k _
    rw [coeff_site]; rfl

end IntegralDual

open IntegralDual in
/-- Both finite sums are integer identities before reduction. The same
determinant works for both, with no scalar division and no size bound. -/
theorem integral_dual (Z : Keys) : Nonempty (IntegralDual Z) := by
  refine ⟨⟨(integral Z).det,coeff Z,unit_det Z,?_,?_⟩⟩
  · intro r hr k hk
    have he := left_sum Z ⟨r,hr⟩ ⟨k,hk⟩
    simpa only [Fin.ext_iff] using he
  · intro x hx t ht
    let i := Z.equivFin ⟨x,hx⟩
    let j := Z.equivFin ⟨t,ht⟩
    have hi : site Z i = x := site_recover Z x hx
    have hj : site Z j = t := site_recover Z t ht
    have h : i = j ↔ x = t := by
      rw [← hi,← hj]
      exact (site_injective Z).eq_iff.symm
    have he := right_sum Z i j
    simpa only [hi,hj,h] using he

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
