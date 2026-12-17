module

public import PolynomialSums
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-! Affine mask trees and the two approximation cases for the weak upper bound. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n s : ℕ}

/-- Read the affine word `X` and share one continuation per key. The continuations
use directions that fix the whole word, even when several words have the same key. -/
@[expose] def WeakPrefixGraft : Prop :=
  ∀ (n p K : ℕ) (R : Type) [Finite R] (U : Submodule F (V n)) (X : V n →ᵃ[F] V p),
    (∀ x, ∃ z ∈ U, X.linear z = x) →
    ∀ (key : V p → R) (m : R → ℕ) (Q : ∀ c, Program n (m c)),
      (∀ c, (Q c).WeakOn (U ⊓ LinearMap.ker X.linear) ∧ m c ≤ K) →
      ∃ (k : ℕ) (P : Program n k), P.WeakOn U ∧
        (∀ z, P.run z = (Q (key (X z))).run z) ∧ k ≤ 2 ^ p - 1 + Nat.card R * K

/-- A Boolean function of r polynomials of degree at most d + 1 approximates f
with error at most 2⁻ᵇ on uniform inputs. -/
@[expose] def LowerApprox (d r b : ℕ) (f : V n → F) : Prop :=
  ∃ (p : Fin r → Coeff n (d + 1)) (combine : V r → F),
    (Nat.card {x : V n // combine (fun i => eval (p i) x) ≠ f x} : ℝ) / 2 ^ n ≤
      1 / (2 : ℝ) ^ b

/-- The affine origin is part of the choice. The cost need not ignore translations of w. -/
@[expose] def GoodMaskSplit (b : ℕ) (B : (V s → F) → ℝ) (f : V n → F) : Prop :=
  ∃ T : (V (n - s) × V s) ≃ᵃ[F] V n,
    (uniformMean fun x => B (fun w => f (T (x, w)))) ≤ 1 / (2 : ℝ) ^ b

/-- The program receives one mask cost and two fixed sizes before n and f are chosen. -/
@[expose] def WeakApproximation : Prop :=
  ∀ d b : ℕ, 1 ≤ d → 1 ≤ b → ∃ s r : ℕ, 1 ≤ s ∧ 1 ≤ r ∧
    ∃ B : (V s → F) → ℝ, MaskCost s B ∧
      ∀ n : ℕ, s < n → ∀ f : Coeff n (d + 2),
        LowerApprox d r b (eval f) ∨ GoodMaskSplit b B (eval f)

/-- One choice of linear coordinates lowers the degree on all parallel m-dimensional slices. -/
@[expose] def MaskDegreeDrop : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 1 ≤ m → ∃ a : ℕ, ∀ f : Coeff (a + m) (D + 1),
    ∃ T : (V a × V m) ≃ₗ[F] V (a + m), ∀ x : V a,
      ∃ p : Coeff m D, ∀ w, eval p w = eval f (T (x, w))

/-- Read a linear prefix and attach one tree per answer. A single cost works for
all coordinate choices, so each truth table can use its best choice. -/
@[expose] def MaskCostStep : Prop :=
  ∀ a m : ℕ, 1 ≤ m → ∀ B : (V m → F) → ℝ, MaskCost m B →
    ∃ C : (V (a + m) → F) → ℝ, MaskCost (a + m) C ∧
      ∀ (T : (V a × V m) ≃ₗ[F] V (a + m)) (g : V (a + m) → F),
        C g ≤ uniformMean fun x => B (fun w => g (T (x, w)))

/-- Independent uniform columns and origin, before imposing full rank. -/
@[expose] def randomMaskMean (B : (V s → F) → ℝ) (f : V n → F) : ℝ :=
  uniformMean fun U : Fin s → V n =>
    uniformMean fun a : V n => B (fun w => f (a + ∑ i, w i • U i))

/-- A character with a nonzero first moment detects lower-degree correlation
unless the random sections already have small mean cost. -/
@[expose] def MaskFourier : Prop :=
  ∀ n d s b : ℕ, ∀ B : (V s → F) → ℝ, (∀ g, 0 ≤ B g ∧ B g ≤ 1) →
    (∀ g : Coeff s (d + 2),
      (uniformMean fun l : V s => B (fun w => eval g w + l ⬝ᵥ w)) ≤ 1 / (2 : ℝ) ^ (b + 2)) →
    ∀ f : Coeff n (d + 2),
      (∃ p : Coeff n (d + 1), 1 / (2 : ℝ) ^ (b + 2 + 2 ^ s) ≤
        |uniformMean fun x => bitSign (eval f x + eval p x)|) ∨
      randomMaskMean B (eval f) ≤ 1 / (2 : ℝ) ^ (b + 1)

/-- Select independent columns, then a complement and an affine origin. -/
@[expose] def MaskSplitting : Prop :=
  ∀ n s b : ℕ, s < n → ∀ (B : (V s → F) → ℝ) (f : V n → F), (∀ g, 0 ≤ B g) →
    randomMaskMean B f ≤ 1 / (2 : ℝ) ^ (b + 1) → GoodMaskSplit b B f

/-- The list length depends only on the target error and the correlation threshold. -/
@[expose] def CorrelationApproximation : Prop :=
  ∀ b e : ℕ, ∃ r : ℕ, 1 ≤ r ∧ ∀ n d : ℕ, ∀ (f : Coeff n (d + 2)) (p : Coeff n (d + 1)),
    1 / (2 : ℝ) ^ e ≤ |uniformMean fun x => bitSign (eval f x + eval p x)| →
      LowerApprox d r b (eval f)

end PolynomialSums
