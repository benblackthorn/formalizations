module

public import Cyc22EraseFee

public section

/- Ordered time indices i and frequency indices j, with the positive
   exponent. Orthogonality here is bilinear; no complex conjugation. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- Fourier phase at the product of two cyclic indices. -/
@[expose] def phase := @Cyc22.LengthInterface.coeff

/-- Forward Fourier transform with coefficients extended to the ambient algebra. -/
@[expose] def fwd (q : ℂ) (X : G → R) (j : G) : R :=
  ∑ i, algebraMap ℂ R (phase q j i) * X i

/-- Dual Fourier sum against a frequency-indexed vector. -/
@[expose] def dual (q : ℂ) (U : G → R) (i : G) : R :=
  ∑ j, algebraMap ℂ R (phase q j i) * U j

theorem fwd_map (φ : R →ₐ[ℂ] S) (q : ℂ) (X : G → R) :
    φ ∘ fwd q X = fwd q (φ ∘ X) := by
  funext j
  simp only [Function.comp_apply,fwd,map_sum,map_mul,φ.commutes]

theorem pair_sum (q : ℂ) (X x D U : G → R)
    (row : ∀ i, D i + dual q U i = 0) :
    (∑ i, D i * (X i - x i)) + ∑ j, U j * (fwd q X j - fwd q x j) = 0 := by
  have exchange : (∑ j, U j * (fwd q X j - fwd q x j)) =
      ∑ i, dual q U i * (X i - x i) := by
    calc
      _ = ∑ j, ∑ i, (algebraMap ℂ R (phase q j i) * U j)*(X i - x i) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [fwd,fwd,← Finset.sum_sub_distrib,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_sub,← mul_assoc,mul_comm (U j)]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [dual,Finset.sum_mul]
  rw [exchange,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← add_mul,row i,zero_mul]

/-- Scalar extension of the reference vector at one coordinate. -/
@[expose] def liftValues (R : Type) [CommRing R] [Algebra ℂ R] (x : G → ℂ) (i : G) : R :=
  algebraMap ℂ R (x i)

/- Local moving chart only. The readback of the one fixed reference
   wave is explicit; it is not inferred from a holder alias. -/

end Cyc22.LengthInterface.Erasure.Moving
end
