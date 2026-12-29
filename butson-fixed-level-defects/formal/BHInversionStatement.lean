module

public import BHSecantCountsStatement

/-! Local return counts and slope indices for inversion fixing zero. -/

public section

namespace Butson.Secant

/-- Inversion has one pair of local counts at zero and another at every other centre. -/
@[expose] def InversionCounts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    b (Equiv.inv (ZMod p)) 0 = p ∧ m (Equiv.inv (ZMod p)) 0 = 2 ∧
    ∀ c : ZMod p, c ≠ 0 → b (Equiv.inv (ZMod p)) c = 3 ∧ m (Equiv.inv (ZMod p)) c = 1

end Butson.Secant
