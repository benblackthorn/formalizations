module

public import Mathlib.Data.ZMod.Basic

public section

open scoped BigOperators

namespace RF.C22ClosedSlotSelectors

local notation "F₁₁" => ZMod 11

/-- Binary mask of eleven residues with the smallest key in the highest position. -/
@[expose] def bits11 (S : Finset F₁₁) : ℕ := ∑ x ∈ S,(2 : ℕ)^(10-x.val)

/-- Cyclic successor on the 462 table indices. -/
@[expose] def rowStep462 (r : Fin 462) : Fin 462 := ⟨(r.val+1)%462,Nat.mod_lt _ (by decide)⟩

end RF.C22ClosedSlotSelectors
