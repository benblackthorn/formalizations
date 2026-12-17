module

public import PSEval
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-! Gradient prescriptions and relations among directional derivatives. -/

public section
noncomputable section
open Classical
open scoped Matrix
namespace PolynomialSums

variable {a l D : ℕ}

private def gradientMatrix (D : ℕ) (X : Fin l → V a) :
    Matrix (Fin l × Fin a) (Term a D) F :=
  Matrix.of fun p s => tangent D (X p.1) (Pi.single p.2 1) s

private theorem gradientMatrix_apply (hg : GradEqSumTangent) (X : Fin l → V a)
    (f : Coeff a D) (i : Fin l) (j : Fin a) :
    (gradientMatrix D X).mulVecLin f (i, j) = grad f (X i) j := by
  rw [hg f (X i) j]
  change (∑ s, tangent D (X i) (Pi.single j 1) s * f s) = _
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem tangent_coordinates (x z : V a) (s : Term a D) :
    ∑ j, tangent D x (Pi.single j 1) s * z j = tangent D x z s := by
  simp only [tangent, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single k]
  · simp [mul_comm]
  · intro j hj
    rw [Pi.single_eq_of_ne (Ne.symm hj), zero_mul, zero_mul]

/-- The transpose sums the derivatives of each monomial in the given directions. -/
private theorem gradientMatrix_transpose (X : Fin l → V a) (z : Fin l × Fin a → F) :
    (gradientMatrix D X)ᵀ.mulVecLin z = ∑ i, tangent D (X i) (fun j => z (i, j)) := by
  funext s
  rw [Finset.sum_apply]
  change (∑ p : Fin l × Fin a, tangent D (X p.1) (Pi.single p.2 1) s * z p) = _
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => tangent_coordinates (X i) (fun j => z (i, j)) s

private theorem relation_card (d : ℕ) (X : Fin l → V a) :
    Nat.card {Z : Fin l → V a // RelationAt d X Z} =
      Nat.card (LinearMap.ker (gradientMatrix (d + 1) X)ᵀ.mulVecLin) := by
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.curry (Fin l) (Fin a) F) ?_)
  intro z
  rw [LinearMap.mem_ker, gradientMatrix_transpose]
  rfl

private theorem rank_kernel_card {m n : Type} [Fintype n] (A : Matrix m n F) :
    2 ^ A.rank * Nat.card (LinearMap.ker A.mulVecLin) = 2 ^ Fintype.card n := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, ZMod.card,
    ← pow_add, ← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_pi]

private theorem prescription_le_kernel (hg : GradEqSumTangent) (X : Fin l → V a)
    (R : V a → V a) :
    Nat.card {f : Coeff a D // ∀ i, grad f (X i) = R (X i)} ≤
      Nat.card (LinearMap.ker (gradientMatrix D X).mulVecLin) := by
  let solutions := {f : Coeff a D // ∀ i, grad f (X i) = R (X i)}
  rcases isEmpty_or_nonempty solutions with hempty | ⟨⟨g⟩⟩
  · rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  refine Nat.card_le_card_of_injective (fun f => ⟨f.val - g.val, ?_⟩) ?_
  · rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    funext ⟨i, j⟩
    rw [gradientMatrix_apply hg, gradientMatrix_apply hg, f.property i, g.property i]
  · intro f₁ f₂ h
    exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))

/-- The number of relations bounds the probability of any prescribed gradient list. -/
theorem moment_of_gradient (d : ℕ) (hg : GradEqSumTangent) : MomentBound d := by
  intro a l X R
  let A := gradientMatrix (d + 1) X
  have harray := rank_kernel_card Aᵀ
  rw [Matrix.rank_transpose, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.mul_comm l a] at harray
  rw [relation_card, ← harray, Fintype.card_fun, ZMod.card, ← rank_kernel_card A,
    ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ A.rank)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (prescription_le_kernel hg X R))

end PolynomialSums
