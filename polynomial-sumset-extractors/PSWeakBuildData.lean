module

public import PSApproxData

/-! Approximation by weak programs using stored coefficients. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- Equal records leave only a prefix-linear difference from the omitted pure
`y` terms of degree `d + 1`. At lower degree this difference vanishes. -/
@[expose] def WeakResidualSplit : Prop :=
  ∀ (p t s d D : ℕ), D ≤ d + 2 → ∀ f : Coeff (p + t + s) D,
    ∃ (key : V p → V ((s + 1) * (t + s + d) ^ d)) (L : V t → V p →ₗ[F] F),
      (D ≤ d + 1 → L = 0) ∧ ∀ x x' y w, key x = key x' →
        eval f (Fin.append (Fin.append x y) w) =
          eval f (Fin.append (Fin.append x' y) w) + L y (x - x')

/-- Share one exact suffix per joint record of the lower-degree polynomials. -/
@[expose] def WeakCombinationBuild : Prop :=
  ∀ (p t d b r : ℕ) (f : V (p + t) → F), LowerApprox d r b f →
    ∃ (m : ℕ) (P : Program (p + t) m), P.IsWeak ∧ programError f P ≤ 1 / (2 : ℝ) ^ b ∧
      m ≤ 2 ^ p + 2 ^ (r * (t + d) ^ d + t)

/-- Share the middle tree per record and the mask tree per record and middle word. -/
@[expose] def WeakSectionBuild : Prop :=
  ∀ (p t s d b : ℕ) (B : (V s → F) → ℝ), MaskCost s B →
    ∀ f : Coeff (p + t + s) (d + 2), GoodMaskSplit b B (eval f) →
    ∃ (m : ℕ) (P : Program (p + t + s) m), P.IsWeak ∧
      programError (eval f) P ≤ 1 / (2 : ℝ) ^ b ∧
      m ≤ 2 ^ p + 2 ^ ((s + 1) * (t + s + d) ^ d + t + s)

end PolynomialSums
