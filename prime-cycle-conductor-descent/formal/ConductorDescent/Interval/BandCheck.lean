module

public import ConductorDescent.Interval.BandData
public import ConductorDescent.Interval.BandLimit

/-!
# The two forced support sizes

For every surviving profile with marked square sum 115
one displacement has mass 42 and the other has mass 49.
The latter cannot be attained without a large source.
-/

public section

namespace ConductorDescent.Interval.Band

universe u v

open Boundary Finset
open scoped Classical

open Third

/-- Pooled capacity with or without the large sources of the second row. -/
@[expose]
def capacity (x y : Row) (h : Fin 3) (drop : Bool) : ℕ :=
  limit false x.2.2.1 (advance h x.2.2.2) + limit drop y.2.2.1 (advance h y.2.2.2)

/-- Mass after the change to the second row's lag convention. -/
@[expose]
def amount (x y : Row) (h : Fin 3) : ℕ :=
  tally shape.1 x h 2 + tally shape.2 y h 2

/-- The first lag gives a support of size six and the second one of size seven. -/
@[expose]
def Forces (x y : Row) (i j : Fin 3) : Prop :=
  amount x y i = 42 ∧ amount x y j = 49 ∧
  capacity x y i false < 14 ∧ capacity x y j false < 14 ∧ capacity x y j true < 7

/-- One large source and three target populations of at least two. -/
@[expose]
def Large (y : Row) : Prop :=
  let a := y.2.2.1
  let b := y.2.2.2
  (a.1 = 6 ∨ a.2.1 = 6 ∨ a.2.2 = 6) ∧ (2 ≤ b.1 ∧ 2 ≤ b.2.1 ∧ 2 ≤ b.2.2)

instance (x y : Row) (i j : Fin 3) : Decidable (Forces x y i j) := by
  unfold Forces
  infer_instance

instance (y : Row) : Decidable (Large y) := by
  unfold Large
  infer_instance

private theorem check :
    ((pool shape).all fun z =>
      decide (square z.1.1 + square z.2.1 = 115 →
        Large z.2 ∧ (Forces z.1 z.2 1 2 ∨ Forces z.1 z.2 2 1))) = true := by
  decide +kernel

theorem forced {x y : Row} (mem : (x,y) ∈ pool shape) (eq : square x.1 + square y.1 = 115) :
    Large y ∧ ∃ i j, Forces x y i j := by
  obtain ⟨large,pair⟩ := of_decide_eq_true (List.all_eq_true.mp check _ mem) eq
  exact ⟨large, pair.elim (fun h => ⟨1,2,h⟩) (fun h => ⟨2,1,h⟩)⟩

end ConductorDescent.Interval.Band
