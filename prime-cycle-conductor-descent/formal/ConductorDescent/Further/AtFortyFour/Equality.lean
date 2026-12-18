module

public import ConductorDescent.Statements.EqualConductors
import ConductorDescent.Further.AtFortyFour.Reduction
import ConductorDescent.Further.AtFortyFour.Projection.TenCases

/-!
# Equality of the two row conductors at order forty-four
-/

public section

namespace ConductorDescent.FortyFour

private theorem group_law {G : Type*} [Group G] [Fintype G] (g : TimeFortyFour G) :
    Fintype.card G = 44 ∧ ∀ x y : G, x*y = y*x := by
  rcases g with h | h <;> obtain ⟨e⟩ := h
  · constructor
    · rw [Fintype.card_congr e.toEquiv]
      decide
    intro x y
    exact e.injective (by rw [e.map_mul, e.map_mul, mul_comm])
  constructor
  · rw [Fintype.card_congr e.toEquiv]
    decide
  intro x y
  exact e.injective (by rw [e.map_mul, e.map_mul, mul_comm])

end ConductorDescent.FortyFour

namespace ConductorDescent

open FortyFour

universe u

/-- The only primes allowed by a completed row are three and five.
For either prime, lifting a single row further than the other is impossible. -/
theorem equal_conductors_at_forty_four :
  ∀ (p a : ℕ) (G : Type u) [Group G] [Fintype G],
    p.Prime → Odd p → 1 ≤ a → TimeFortyFour G →
    ∀ A B : G → ℂ, (A, B) ∈ normalizedPairs (p ^ a) G →
      rowConductor A = rowConductor B := by
  intro p a G inst _ hp odd pos g A B pair
  obtain ⟨size,comm⟩ := group_law g
  let : CommGroup G := { inst with mul_comm := comm }
  obtain ⟨which,_⟩ := row_at_forty_four p a G hp odd pos size A pair.1.1 pair.2.1
  rcases which with rfl|rfl
  · exact agree hp odd pos size (fun _ => Lift.impossible) A B pair
  exact at_five pos size A B pair

end ConductorDescent
