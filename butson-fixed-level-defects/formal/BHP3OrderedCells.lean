module

public import Mathlib.Analysis.Complex.Basic

public section

namespace BHP3Rect.Stack

/-- Linear equivalence between matrix entries and functions on ordered pairs. -/
@[expose] def flatten (I K : Type) [Field K] : Matrix I I K ≃ₗ[K] (I × I → K) where
  toFun X p := X p.1 p.2
  invFun x := Matrix.of fun i j => x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BHP3Rect.Stack

namespace BHP3Rect.Numbered
open scoped ComplexConjugate

variable {I K : Type} [Fintype I] [Field K]

/-- Linearized orthogonality space over the given coefficient field. -/
@[expose] def rows (σ : K →+* ℂ) (H : Matrix I I ℂ) : Submodule K (Matrix I I K) where
  carrier := {X | ∀ i k, i ≠ k →
    (∑ j : I, H i j * conj (H k j) * (σ (X i j) - σ (X k j))) = 0}
  zero_mem' := by
    intro i k _
    simp
  add_mem' := by
    intro X Y hX hY i k hik
    have e := congrArg₂ (· + ·) (hX i k hik) (hY i k hik)
    rw [add_zero,← Finset.sum_add_distrib] at e
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.add_apply,map_add]
    ring1
  smul_mem' := by
    intro c X hX i k hik
    have e := congrArg (fun z : ℂ => σ c * z) (hX i k hik)
    simp only [mul_zero,Finset.mul_sum] at e
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.smul_apply,smul_eq_mul,map_mul]
    ring1

end BHP3Rect.Numbered
