module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Ring.Subring.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower

/-- The explicit integral order, without any equality to a full ring of integers. -/
noncomputable abbrev palette (ρ : ℂ) := Subring.closure ({ρ} : Set ℂ)

/-- Complex number times its conjugate. -/
noncomputable abbrev mass (z : ℂ) : ℂ := z * (starRingEnd ℂ) z

/-- Membership in the palette scaled by the given factor. -/
@[expose] def cut (ρ δ x : ℂ) : Prop := ∃ a ∈ palette ρ, x = δ * a

/-- Descent retains the exact two norms, not only their residues. -/
@[expose] def removes (ρ δ : ℂ) : Prop :=
  δ ∈ palette ρ ∧ δ ≠ 0 ∧
    ∀ x y t : ℂ, x ∈ palette ρ → y ∈ palette ρ → t ∈ palette ρ →
      mass x + mass y = mass δ * t →
        ∃ a b : ℂ, a ∈ palette ρ ∧ b ∈ palette ρ ∧
          x = δ * a ∧ y = δ * b ∧ mass a + mass b = t

/-- Power of the given root with exponent three to the specified depth. -/
noncomputable abbrev third (ρ : ℂ) (s : ℕ) := ρ ^ (3 ^ s)
/-- Difference of the derived root and its square. -/
noncomputable abbrev lambda (ρ : ℂ) (s : ℕ) := third ρ s - (third ρ s) ^ 2

/-- Every alternating pair of the indicated norm sum can be divided
inside the same order, uniformly in the 3-power alphabet and exponent. -/
@[expose] def exactDivision : Prop :=
  ∀ (s a : ℕ) (ρ x y : ℂ), IsPrimitiveRoot ρ (3 ^ (s + 1)) →
    x ∈ palette ρ → y ∈ palette ρ → mass x + mass y = 2 * 3 ^ a →
      ∃ z w : ℂ, z ∈ palette ρ ∧ w ∈ palette ρ ∧
        x = lambda ρ s ^ a * z ∧ y = lambda ρ s ^ a * w ∧ mass z + mass w = 2

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower
