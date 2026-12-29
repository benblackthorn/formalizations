module

public import BHCatalogueListStatement
public import BHCatalogueProofStatement
public import BHCataloguePacked

/-! Interfaces for the separately checked real and rational certificates.
Only the numerical table and its physical meaning enter the claim. -/

public section

namespace BHCatalogue

/-- The natural number whose 183-bit limbs are supplied least significant first. -/
@[expose] def ofDigits (xs : List ℕ) : ℕ := xs.foldr (fun a x => a + 2^183*x) 0

/-- Direct finite checks on the exponents and the proposed dimensions. -/
@[expose] def Metadata (a : Entry) : Prop :=
  Balanced (decode a.word) ∧ Dephased (decode a.word) ∧ Level (decode a.word) a.level ∧
    a.rational ≤ a.real ∧ a.real - a.rational ≤ 5 ∧ (a.rational < a.real → a.level = 8)

/-- Packed evidence for the rational dimension. -/
@[expose] def CheckedQ (a : Entry) : Prop :=
  ∃ b p, Good false (decode a.word) a.rational b p

/-- Packed evidence for the real dimension, together with the finite checks. -/
@[expose] def CheckedR (a : Entry) : Prop :=
  Metadata a ∧ ∃ b p, Good true (decode a.word) a.real b p

end BHCatalogue
