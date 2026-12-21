module

/- Extracted from Inner Product against Low Probabilistic Rank, commit 18bf05d.
   See PROVENANCE.md for the omitted declarations and changes to headings. -/

public import WalshRank

import WGLeaves

/-! # Coset leaves -/

public section
noncomputable section
open Classical

namespace WalshRank.Gates

/-- A coset of a binary subspace is tested by equality of two quotient labels. -/
theorem affine_leaf : AffineLeaf := by
  intro n H p
  let leftLabel (x : Word n) : (Word n × Word n) ⧸ H :=
    Submodule.Quotient.mk (x, 0)
  let rightLabel (y : Word n) : (Word n × Word n) ⧸ H :=
    Submodule.Quotient.mk (p - (0, y))
  have hlabel (x y : Word n) : leftLabel x = rightLabel y ↔ (x, y) - p ∈ H := by
    simp only [leftLabel, rightLabel, Submodule.Quotient.eq, sub_sub_eq_add_sub,
      Prod.mk_add_mk, add_zero, zero_add]
  simpa only [hlabel] using equality_leaf n _ leftLabel rightLabel

end WalshRank.Gates
