module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic

public section

namespace RF.CyclicRootRoles.T51

/-- The whole set of solutions of the product and interval equations at order fourteen. -/
@[expose] def ListsAll (s : Finset (ZMod 14 → ℂ)) : Prop :=
  ∀ u, u ∈ s ↔
    (∏ a : ZMod 14, u a) = 1 ∧
    ∀ h : ℕ, 1 ≤ h → h ≤ 13 →
      (∑ i : ZMod 14, ∏ a ∈ Finset.range h, u (i + (a : ZMod 14))) = 0

/-- Divisibility for distinct solutions, independently of scheme length. -/
@[expose] def DistinctAt14 : Prop :=
  ∀ s : Finset (ZMod 14 → ℂ), ListsAll s →
    14 ∣ s.card ∧ s.card ≠ 8464307 ∧ 8464307 % 14 = 5

end RF.CyclicRootRoles.T51
