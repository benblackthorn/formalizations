module

public import ConductorDescent.Interval.Upper.EdgeWeights
public import ConductorDescent.Interval.BlockCrossings
public import ConductorDescent.Interval.LagCounts
import ConductorDescent.Interval.SingleCuts

/-!
# Product counts by source and target block

The incidence number at lag t has one contribution for each
site whose translate lies in the target. As t varies these
incidences count every ordered pair of sites exactly once.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}

namespace Blocks

variable (W : Blocks r A)

/-- Sites of one indexed block. -/
@[expose]
noncomputable def sites (i : Option (Fin 3)) := univ.filter fun x => W.index x = i

theorem card_sites (i : Option (Fin 3)) : (W.sites i).card = sizeOfBlock r i := W.sizes i

variable [Group G]

/-- Count actual site pairs on the edge at lag t. -/
@[expose]
noncomputable def flow (t : G) : Weights :=
  fun i j => cuts (W.sites i) (W.sites j) t

theorem incidence (hk : k ≠ 0) (row : IsRow k A) (t : G) (z : ℂ) :
    powerCount r z (products t A) = edges W.label z (W.flow t) := by
  let g (i j : Option (Fin 3)) (x : G) :=
    if W.index x = i then if W.index (x * t) = j then
      if W.label i / W.label j = z then 1 else 0 else 0 else 0
  have point (x : G) : (if (A x * star (A (x * t))) ^ r = z then 1 else 0) =
      ∑ i, ∑ j, g i j x := by
    rw [star_eq_inv hk (row _), ← div_eq_mul_inv, div_pow, W.letters, W.letters]
    simp [g]
  rw [products, powerCount_row]
  simp_rw [point]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [flow, cuts, card_filter, sites, sum_filter]
  by_cases e : W.label i / W.label j = z <;> simp [g, e, sites]

theorem flow_le (t : G) (i j : Option (Fin 3)) :
    W.flow t i j ≤ min (sizeOfBlock r i) (sizeOfBlock r j) := by
  rw [← W.card_sites i, ← W.card_sites j, flow]
  apply le_min
  · exact card_filter_le _ _
  rw [← cuts_inv]
  exact card_filter_le _ _

theorem flow_sum (i j : Option (Fin 3)) :
    ∑ t, W.flow t i j = sizeOfBlock r i * sizeOfBlock r j := by
  rw [← W.card_sites i, ← W.card_sites j]
  exact cuts_sum _ _

end Blocks

end ConductorDescent.Interval.Upper
