module

public import CensusDefinitions

public section

namespace Census.TernaryFactor

/-- Reconstructing ternary words from integral factors and their coefficient residues. -/
@[expose] def FactorReconstruction : Prop :=
  (∀ (n : ℕ) [NeZero n] (a : Word n) (x : ZMod n → IntegralEisenstein), Factor a x →
    (∀ j, residue (x j) = 1) → ∃ b : Word n, Pair a b ∧ ∀ j, x j = integralLetter (b j)) ∧
  (∀ (n : ℕ) [NeZero n], (n : F) = -1 →
    ∀ (a : Word n) (x : ZMod n → IntegralEisenstein), Factor a x →
    ∀ c : ZMod n, (∀ j, residue (x (c-j)) = residue (x j)) → Physical a x) ∧
  (∀ (n : ℕ) [NeZero n] (d : ℕ), (n : F) = -1 → 0 < d → (3 : ZMod n)^d = -1 →
    ∀ (a : Word n) (x : ZMod n → IntegralEisenstein), Factor a x → Physical a x) ∧
  (∀ a : Word 50, (∃ b, Pair a b) ↔ ∃ x, Factor a x)

end Census.TernaryFactor
