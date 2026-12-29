module

public import BHSecantOrbitBase

/-! Return cycles for the exceptional block at a single twist. -/

public section

namespace Butson.Secant.Orbit

/-- The invariant modes of one twist give the full real count. -/
@[expose] def SingleRank : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (π : Equiv.Perm (ZMod p)),
    Module.finrank ℂ (values (blocks π) {1}) = realCount π

end Butson.Secant.Orbit
