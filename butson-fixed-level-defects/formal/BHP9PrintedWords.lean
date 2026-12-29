module

public import BHP9PrintedLink
public import BHP9ClockPhysical
public import BHC5OrdinaryTrace
public import Mathlib.Data.Fintype.Pi

public section

noncomputable section
namespace BHP9.Printed.Link
open Butson.SheetMeasure.Moments (tensor)
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Apply a site permutation independently to all letters of a tensor word. -/
def onWord (r : ℕ) (e : Equiv.Perm I) : Equiv.Perm (Fin r → I) where
  toFun w := fun t => e (w t)
  invFun w := fun t => e.symm (w t)
  left_inv w := funext fun t => e.symm_apply_apply (w t)
  right_inv w := funext fun t => e.apply_symm_apply (w t)

/-- Extend a seed permutation by the identity on the Fourier coordinate. -/
def onSite (q : ℕ) (e : Equiv.Perm I) : Equiv.Perm (I × ZMod q) where
  toFun i := (e i.1, i.2)
  invFun i := (e.symm i.1, i.2)
  left_inv i := Prod.ext (e.symm_apply_apply i.1) rfl
  right_inv i := Prod.ext (e.apply_symm_apply i.1) rfl

private theorem prod_unit {r : ℕ} (f : Fin r → ℂ) (h : ∀ t, f t * conj (f t) = 1) :
    (∏ t, f t) * conj (∏ t, f t) = 1 := by
  rw [map_prod, ← Finset.prod_mul_distrib]
  simp only [h, Finset.prod_const_one]

variable {A B : Matrix I I ℂ} (e : Link A B)

/-- Tensor the phase equivalence by multiplying the row and column factors along each word. -/
def words (r : ℕ) : Link (tensor r A) (tensor r B) where
  R := onWord r e.R
  C := onWord r e.C
  L w := ∏ t, e.L (w t)
  T w := ∏ t, e.T (w t)
  left w := prod_unit (fun t => e.L (w t)) (fun t => e.left (w t))
  right w := prod_unit (fun t => e.T (w t)) (fun t => e.right (w t))
  entry := by
    intro i j
    change (∏ t : Fin r, A (i t) (j t)) = (∏ t, e.L (i t)) *
      (∏ t, e.T (j t)) * ∏ t, B (e.R (i t)) (e.C (j t))
    simp only [e.entry, Finset.prod_mul_distrib]

/-- Extend the phase equivalence across an unchanged Fourier factor. -/
def withClock (q : ℕ) (η : ℂ) :
    Link (Clock.inflate q A η) (Clock.inflate q B η) where
  R := onSite q e.R
  C := onSite q e.C
  L i := e.L i.1
  T j := e.T j.1
  left i := e.left i.1
  right j := e.right j.1
  entry := by
    intro i j
    change A i.1 j.1 * η ^ (i.2 * j.2).val =
      e.L i.1 * e.T j.1 *
        (B (e.R i.1) (e.C j.1) * η ^ (i.2 * j.2).val)
    rw [e.entry, mul_assoc]

end BHP9.Printed.Link
end
