module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial
open scoped BigOperators

/-- Evaluation at a square-zero displacement keeps only the constant and first-order terms. -/
theorem eval_sq_zero_first_order {σ k A : Type*} [Fintype σ]
    [CommRing k] [CommRing A] (c : k →+* A) (a : σ → k) (d : σ → A)
    (sq : ∀ i j, d i * d j = 0) (f : MvPolynomial σ k) :
    eval₂Hom c (fun i => c (a i) + d i) f =
      c (eval a f) + ∑ j, c (eval a (pderiv j f)) * d j := by
  classical
  let ev : MvPolynomial σ k →+* A := c.comp (eval a)
  let E : MvPolynomial σ k →+* A := eval₂Hom c (fun i => c (a i) + d i)
  let lin (f : MvPolynomial σ k) := ∑ j, ev (pderiv j f) * d j
  have eX (i : σ) : E (X i) = ev (X i) + d i := by simp [E, ev]
  change E f = ev f + lin f
  induction f using MvPolynomial.induction_on with
  | C r =>
      simp [E, ev, lin]
  | add f g hf hg =>
      have lin_add : lin (f + g) = lin f + lin g := by
        simp only [lin, map_add, add_mul, Finset.sum_add_distrib]
      rw [map_add E, hf, hg, map_add ev, lin_add]
      ring
  | mul_X f i hf =>
      have cross : lin f * d i = 0 := by
        simp [lin, Finset.sum_mul, mul_assoc, sq]
      have first :
          (∑ j, (ev (pderiv j f) * ev (X i)) * d j) =
            ∑ j, (ev (pderiv j f) * d j) * ev (X i) :=
        Finset.sum_congr rfl fun j _ => by ring
      have second :
          (∑ j, (ev f * ev (pderiv j (X i))) * d j) = ev f * d i := by
        calc
          _ = (ev f * ev (pderiv i (X i))) * d i :=
            Finset.sum_eq_single i
              (fun j _ hj => by simp [pderiv_X_of_ne hj.symm]) (by simp)
          _ = _ := by simp
      have lin_mul : lin (f * X i) = lin f * ev (X i) + ev f * d i := by
        calc
          _ = (∑ j, (ev (pderiv j f) * ev (X i)) * d j) +
              (∑ j, (ev f * ev (pderiv j (X i))) * d j) := by
            simp only [lin, pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
          _ = _ := by rw [first, second, ← Finset.sum_mul]
      rw [map_mul E, hf, eX i, map_mul ev, lin_mul]
      calc
        _ = ev f * ev (X i) + (lin f * ev (X i) + ev f * d i) + lin f * d i := by ring
        _ = _ := by rw [cross, add_zero]

/-- First-order Taylor identity in the actual polynomial quotient
by the square of the evaluation ideal, optionally with other rows imposed. -/
theorem point_taylor_mod {σ k : Type*} [Fintype σ] [CommRing k]
    (a : σ → k) (K : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) :
    let p := RingHom.ker (eval a)
    let q := Ideal.Quotient.mk (K ⊔ p ^ 2)
    q f = q (C (eval a f)) + ∑ j, q (C (eval a (pderiv j f))) * q (X j - C (a j)) := by
  classical
  let p := RingHom.ker (eval a)
  let q := Ideal.Quotient.mk (K ⊔ p ^ 2)
  let c := q.comp (C : k →+* MvPolynomial σ k)
  let d (i : σ) := q (X i - C (a i))
  have delta (i : σ) : (X i - C (a i) : MvPolynomial σ k) ∈ p := by
    change eval a (X i - C (a i)) = 0
    simp
  have sq (i j : σ) : d i * d j = 0 := by
    change q (X i - C (a i)) * q (X j - C (a j)) = 0
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_sup_right
    rw [pow_two]
    exact Ideal.mul_mem_mul (delta i) (delta j)
  have same : eval₂Hom c (fun i => c (a i) + d i) = q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [c]
    · intro i
      simp only [eval₂Hom_X', c, d, RingHom.comp_apply, map_sub]
      ring
  have out := eval_sq_zero_first_order c a d sq f
  rw [same] at out
  exact out

end RF.CyclicRootRoles.At22.Nearby
