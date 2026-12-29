module

public import Cyc22SquareKeys
public import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators

noncomputable section

/-- A pair of exact integral inverse identities with the same scalar.
Only after establishing both identities is the scalar reduced modulo 11. -/
structure IntegralDual (Z : Keys) where
  /-- Common integer normalization factor of the dual coefficients. -/
  D : ℤ
  /-- Integral dual weights indexed by row order and residue. -/
  mu : ℕ → ZMod 11 → ℤ
  unit : (D : ZMod 11) ≠ 0
  low : ∀ r < Z.card, ∀ k < Z.card,
    (∑ x ∈ Z, mu r x * (x.val : ℤ) ^ k) = if r = k then D else 0
  inverse : ∀ x ∈ Z, ∀ t ∈ Z,
    (∑ r ∈ Finset.range Z.card, (x.val : ℤ) ^ r * mu r t) = if x = t then D else 0

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
