/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting

/-!
# Partial Hadamard matrices and sign words

A `t`-tuple of Boolean words of length `n` gives the sign matrix with entry `1` for
`true` and `-1` for `false` (`matrixOfWords`), and every sign matrix arises from exactly
one tuple.
-/

public section

namespace HadamardCount.PartialHadamard

open Matrix
open scoped BigOperators

/-- The sign of a Boolean is `1` or `-1`. -/
theorem extensionSign_isSign (x : Bool) :
    extensionSign x = 1 ∨ extensionSign x = -1 := by
  cases x <;> simp [extensionSign]

/-- The square of the sign of a Boolean is `1`. -/
@[simp] theorem extensionSign_mul_self (x : Bool) :
    extensionSign x * extensionSign x = 1 := by
  rcases extensionSign_isSign x with h | h <;> simp [h]

/-- `matrixOfWords` is injective. -/
theorem matrixOfWords_injective {t n : ℕ} : Function.Injective (@matrixOfWords t n) := by
  intro p q h
  funext i j
  have hc := congrArg (fun A : Matrix (Fin t) (Fin n) ℤ => A i j) h
  change extensionSign (p i j) = extensionSign (q i j) at hc
  cases hp : p i j <;> cases hq : q i j <;> simp_all [extensionSign]

@[simp] theorem matrixOfWords_apply {t n : ℕ} (b : Fin t → Fin n → Bool)
    (i : Fin t) (j : Fin n) : matrixOfWords b i j = extensionSign (b i j) := rfl

theorem matrixOfWords_sign {t n : ℕ} (b : Fin t → Fin n → Bool) :
    IsSignMatrix t n (matrixOfWords b) :=
  fun i j => extensionSign_isSign (b i j)

theorem exists_matrixOfWords {t n : ℕ} (A : Matrix (Fin t) (Fin n) ℤ)
    (hA : IsSignMatrix t n A) : ∃ b, matrixOfWords b = A := by
  refine ⟨fun i j => decide (A i j = 1), ?_⟩
  ext i j
  rcases hA i j with h | h <;> simp [extensionSign, h]

end HadamardCount.PartialHadamard
