module

public import BHT11PrescribedStatements
public import BHT11FifthNamed
import BHT11DirectIntrinsic

public section

namespace BHT11Prescribed.Direct

open BHT11FifthGap.Explicit (model witness literal original_predicate)

/-- The fifth seed is fixed before the clock height, separately from the level towers. -/
theorem realization :
    (∀ (q : ℕ) [NeZero q], BHT11Levels.earlier q) ∧ witness model :=
  ⟨@BHT11Direct.Bridge.earlier, literal⟩

theorem answer : BHT11Prescribed.claim :=
  ⟨realization.1, original_predicate.mpr ⟨model, realization.2⟩⟩

end BHT11Prescribed.Direct
