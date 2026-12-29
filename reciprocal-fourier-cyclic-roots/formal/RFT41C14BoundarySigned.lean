module

public import RFT41C14BoundaryLower

public section

/- The actual test rows have positive signs on the first bit, and
   a minus on the short source part only for the second bit. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Paired
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Prime
open Polynomial
open scoped Classical

variable {n m k : ℕ} {q : ℂ}

/-- Fourier evaluation using the exponents of one enumeration. -/
@[expose] def evalRow (q : ℂ) (A : Cut k) (v : Fin k → ℂ) (t : K) :=
  ∑ i, (-q)^(A.pow i * t.val) * v i

theorem vanish (hq : IsPrimitiveRoot q 14) (le : m ≤ n)
    (A : Cut n) (B : Cut m) (C : Cut n) (D : Cut m)
    (v : Fin n → ℂ) (w : Fin m → ℂ)
    (p : ∀ i, evalRow q A v (C.key i) + evalRow q B w (C.key i) = 0)
    (r : ∀ i, evalRow q A v (D.key i) - evalRow q B w (D.key i) = 0) :
    v = 0 ∧ w = 0 := by
  let a : Ix n m → ℕ := Sum.elim A.pow B.pow
  let z : Ix n m → ℂ := Sum.elim v w
  let signed : Ix n m → ℂ := Sum.elim v (-w)
  have l (i : Fin n) : (∑ j, (-q)^(a j * C.pow i) * z j) = 0 := by
    rw [Fintype.sum_sum_type]
    exact p i
  have s (i : Fin m) : (∑ j, (-q)^(a j * D.pow i) * signed j) = 0 := by
    rw [Fintype.sum_sum_type]
    change evalRow q A v (D.key i) +
      (∑ j, (-q)^(B.pow j * (D.key i).val) * (-w j)) = 0
    simp only [mul_neg,Finset.sum_neg_distrib,← sub_eq_add_neg]
    exact r i
  let M := (aeval (-q) : ℤ[X] →ₐ[ℤ] ℂ).mapMatrix (table A B C D)
  have inj : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr (exact_det A B C D le hq)))
  have all : z = 0 := by
    apply inj
    funext i
    change (∑ j, aeval (-q) (table A B C D i j) * z j) = ∑ j, M i j * (0:ℂ)
    simp only [mul_zero,Finset.sum_const_zero]
    cases i with
    | inl i =>
      have h := lowered hq a C z l i
      rw [Fintype.sum_sum_type] at h ⊢
      exact h
    | inr i =>
      have h := lowered hq a D signed s i
      rw [Fintype.sum_sum_type] at h ⊢
      change (∑ j, aeval (-q) (term D i (A.pow j)) * v j) +
        (∑ j, aeval (-q) (term D i (B.pow j)) * (-w j)) = 0 at h
      change (∑ j, aeval (-q) (term D i (A.pow j)) * v j) +
        (∑ j, aeval (-q) (-term D i (B.pow j)) * w j) = 0
      simpa only [map_neg,neg_mul,mul_neg] using h
  exact ⟨funext fun i => congrFun all (.inl i),funext fun j => congrFun all (.inr j)⟩

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Paired
