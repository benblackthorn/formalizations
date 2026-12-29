module

public import BHP3StackRead

public section

/- Identify the actual coefficient H_ij · conj H_kj of the printed
ordered tangent. A phase homomorphism is not assumed unitary. -/
namespace BHP3Rect.Stack
open scoped ComplexConjugate
open Rows

export Butson.SheetMeasure (phase_conj)

variable {I K : Type} [Field K] [Fintype I]

theorem literal_tangent (σ : K →+* ℂ) (χ : Phase ℂ)
    (A : I → I → F) (X : Matrix I I K) :
    X ∈ tangent σ χ A ↔
      ∀ i k, i ≠ k → (∑ j : I, χ.val (A i j) * conj (χ.val (A k j)) *
        (σ (X i j) - σ (X k j))) = 0 := by
  rw [tangent_iff]
  change Valid χ A 1 (fun p => σ (X p.1 p.2)) ↔ _
  simp only [Valid,Rows.residual,weight,one_mul,sub_eq_add_neg,χ.add,phase_conj]

end BHP3Rect.Stack
