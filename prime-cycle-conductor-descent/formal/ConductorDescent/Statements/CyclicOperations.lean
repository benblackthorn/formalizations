module

public import ConductorDescent.Statements.CyclicPairs
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Operations on cyclic pairs

Translation and the adjoint act on either row separately. The time automorphism
and the power coprime to the alphabet order are common to both rows.
-/

public section

namespace ConductorDescent

/-- A power coprime to the alphabet order acts on the roots through an
automorphism of the field they generate, fixing the constants `-1` and `-2`. -/
@[expose]
def AlphabetPowers : Prop :=
  ∀ k m : ℕ, 0 < k → m.Coprime k →
    let K := Subfield.closure (roots k)
    ∃ σ : K ≃+* K, σ (-1) = -1 ∧ σ (-2) = -2 ∧
      ∀ z : K, (z : ℂ) ∈ roots k → (σ z : ℂ) = (z : ℂ) ^ m

/-- Translation and the adjoint preserve the autocorrelation of a row.
A time automorphism acts on lags by the same automorphism. -/
@[expose]
def CyclicLags : Prop :=
  ∀ (k n : ℕ) [NeZero n], 0 < k → 1 < n →
    ∀ W : CyclicTime n → ℂ, IsRow k W → ∀ t : CyclicTime n,
      autocorrelation (fun x => star (W x⁻¹)) t = autocorrelation W t ∧
      (∀ u : CyclicTime n, autocorrelation (fun x => W (x * u)) t = autocorrelation W t) ∧
      ∀ σ : CyclicTime n ≃* CyclicTime n, autocorrelation (W ∘ σ) t = autocorrelation W (σ t)

/-- Each operation defining a class of cyclic pairs preserves normalized pairs. -/
@[expose]
def CyclicOperations : Prop :=
  ∀ (k n : ℕ) [NeZero n], 0 < k → 1 < n →
    ∀ P ∈ normalizedPairs k (CyclicTime n), ∀ Q : CyclicPair n,
      CyclicMove k P Q → Q ∈ normalizedPairs k (CyclicTime n)

end ConductorDescent
