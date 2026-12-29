module

public import Cyc22L198Graph
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Cyc22L198CovectorRows

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial
noncomputable section

/-- The local scalar statement produces actual rows of the saturated
    graph ideal, not merely equations in the special quotient. -/
theorem cleared_coordinate {h : Weight} {i : G} {m : Mark} {z : Pair}
    (point : atBoundary h i m z) (one : localUnitLength h i m z) (j : MovingSlot) :
    ∃ s b : Ambient, eval (evaluateAt z) s ≠ 0 ∧
      s * (X j - C (evaluateAt z j)) - epsVar * b ∈ graphClosure h i m := by
  obtain ⟨a, ⟨s, hs, he⟩, _⟩ := one (X j) 1 (by rw [map_one]; exact one_ne_zero)
  rw [mul_one] at he
  have hz := point.2.2 _ he
  rw [map_mul, map_sub, eval_X, eval_C] at hz
  have ja : evaluateAt z j = a :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs)
  have ins : s * (X j - C a) ∈ Ideal.span {epsVar} ⊔ graphClosure h i m := by
    rw [sup_comm]
    exact he
  obtain ⟨b, f, hf, eq⟩ := Ideal.mem_span_singleton_sup.mp ins
  refine ⟨s, b, hs, ?_⟩
  have normalized : s * (X j - C (evaluateAt z j)) - epsVar * b = f := by
    apply sub_eq_iff_eq_add.mpr
    rw [ja, ← eq, add_comm (b * epsVar) f, mul_comm b epsVar]
  rwa [normalized]

/-- The vertical derivative of a cleared coordinate row at the
    zero-parameter point is diagonal; no reduction of the ideal is used. -/
theorem cleared_coordinate_pderiv (z : Pair) (j k : MovingSlot) (hk : k ≠ none)
    (s b : Ambient) :
    eval (evaluateAt z)
      (pderiv k (s * (X j - C (evaluateAt z j)) - epsVar * b)) =
        if j = k then eval (evaluateAt z) s else 0 := by
  classical
  have he : pderiv k epsVar = 0 := pderiv_X_of_ne (Ne.symm hk)
  have ee : eval (evaluateAt z) epsVar = 0 := by
    rw [epsVar, eval_X]; rfl
  simp only [map_sub, pderiv_mul, pderiv_C, map_add, map_mul,
    eval_X, eval_C, he, ee, sub_self, sub_zero, mul_zero, zero_mul, zero_add]
  by_cases hj : j = k
  · subst j
    simp only [pderiv_X_self, map_one, mul_one, ite_true]
  simp only [pderiv_X_of_ne hj, map_zero, mul_zero, ite_eq_right hj]

/-- The parameter is regular on the original contracted quotient,
    even though it vanishes on the special fibre. -/
theorem parameter_cancel {h : Weight} {i : G} {m : Mark} {p : Ambient}
    (hit : epsVar * p ∈ graphClosure h i m) : p ∈ graphClosure h i m := by
  obtain ⟨n, hn⟩ := (Overlap.closure_test _).mp hit
  apply (Overlap.closure_test _).mpr
  refine ⟨n + 1, ?_⟩
  rw [pow_succ]
  have eq : ((epsVar * gVar)^n * (epsVar * gVar)) * p =
      gVar * ((epsVar * gVar)^n * (epsVar * p)) := by ac_rfl
  rw [eq]
  exact Ideal.mul_mem_left _ _ hn

end
end RF.CyclicRootRoles.At22.Nearby
