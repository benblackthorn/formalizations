module

public import Cyc22TinyPlace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

noncomputable section
namespace Cyc22Tiny11
open scoped BigOperators Classical

theorem primeFactTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
attribute [local instance] Cyc22Tiny11.primeFactTwo

/-- The eleven terms of the geometric sum, also used over the polynomial ring. -/
private def geom {R : Type} [Semiring R] (x : R) : R :=
  x^0 + x^1 + x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10

private theorem geom_degree (K : Type) [Field K] :
    (geom (Polynomial.X : Polynomial K)).degree ≠ 0 := by
  have top : (geom (Polynomial.X : Polynomial K)).coeff 10 = 1 := by
    simp only [geom, Polynomial.coeff_add, Polynomial.coeff_X_pow]; simp
  intro d
  have off : (geom (Polynomial.X : Polynomial K)).coeff 10 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [d]; decide)
  exact one_ne_zero (top.symm.trans off)

private theorem build_place (K : Type) [Field K] [IsAlgClosed K] (two : (2 : K) = 0) :
    Nonempty (Place K) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (geom (Polynomial.X : Polynomial K)) (geom_degree K)
  change Polynomial.eval z (geom (Polynomial.X : Polynomial K)) = 0 at hz
  have zero : geom z = 0 := by
    simpa only [geom, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X] using hz
  refine ⟨⟨z,two,?_,?_⟩⟩
  · apply sub_eq_zero.mp
    calc
      z^11 - 1 = (z - 1) * geom z := by unfold geom; ring
      _ = 0 := by rw [zero,mul_zero]
  · intro bad
    have one : geom (1 : K) = 1 := by
      calc
        geom (1 : K) = 1 + 5 * 2 := by unfold geom; ring
        _ = 1 := by rw [two,mul_zero,add_zero]
    rw [bad,one] at zero
    exact one_ne_zero zero

theorem binary_place : Nonempty (Place (AlgebraicClosure (ZMod 2))) := by
  apply build_place
  simpa using CharP.cast_eq_zero (AlgebraicClosure (ZMod 2)) 2

end Cyc22Tiny11
end
