module

public import BHT11LevelsStatement
import BHT11DirectPrimitive

public section

namespace BHT11Direct.Bridge

theorem counted (q : ℕ) [NeZero q] :
    Fintype.card ((ZMod q)ˣ) = Nat.totient q := by
  apply ZMod.card_units_eq_totient

theorem earlier (q : ℕ) [NeZero q] : BHT11Levels.earlier q :=
  from_count q (counted q)

end BHT11Direct.Bridge
