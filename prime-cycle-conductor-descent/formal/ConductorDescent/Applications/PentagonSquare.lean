module

public import ConductorDescent.Applications.PentagonTrail
import ConductorDescent.Applications.PentagonDensity
public import ConductorDescent.Applications.PureAt
import ConductorDescent.Boundary.Roots

/-!
# Two time comparisons for the census at all powers

Use the projected half-turn for the signed alphabet. At order
twenty-five there is no such projection. Instead a nontrivial pair
must survive both sign obstructions and the test for an isolated
digit.
-/

public section

namespace ConductorDescent.Pentagon

/-- Extra conditions on the inventories at the second power. -/
@[expose]
def Restricted (a b : Stock 5) : Prop := Thick a b ∧ Blocked a b

theorem pure_at_square (hc : Criterion 2)
    (he : Exclusion False Restricted) : PureAt 5 := by
  intro A B hp ha hb
  have hζ := Boundary.root_primitive (5*5) (by decide)
  obtain ⟨u, hu⟩ := readable hζ ha
  obtain ⟨v, hv⟩ := readable hζ hb
  have cu := hu.complete hζ hp.2.2.1
  have cv := hv.complete hζ hp.2.2.2.1
  have cp := pooled_of_split hζ hu hv hp
  suffices h : Pure u ∧ Pure v from ⟨hu.pure hζ h.1, hv.pure hζ h.2⟩
  by_contra hn
  have hr : Restricted (number u) (number v) :=
    ⟨dense_of_split hζ hu hv hp, (blocked_iff u v).mpr (obstructed hc cu cv cp hn)⟩
  exact he _ _ (cp.third cu cv hn hr (fun _ _ h => h.elim))

end ConductorDescent.Pentagon
