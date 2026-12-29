module

public import BHT11LevelsStatement
public import BHT11FifthGapStatement

public section

namespace BHT11Prescribed

/-- Equality at the exceptional levels, exact-level towers and their
    seed bound, and the separate order-25 fifth-root example. -/
@[expose] def claim : Prop :=
  (∀ (q : ℕ) [NeZero q], BHT11Levels.earlier q) ∧
  BHT11FifthGap.printed

end BHT11Prescribed
