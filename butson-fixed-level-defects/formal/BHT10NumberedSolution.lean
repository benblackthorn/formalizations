module

public import BHT10NumberedStatement
import BHT10NamedContrasts
import BHT10InversionContrast

public section

namespace BHT10Inversion.Examples.Solution

open Butson.OrderedFive.Display (board)
open scoped ComplexConjugate

theorem answer : claim := numbered

/-- The actual p = 5 instance and the two distinct original inputs.
    The rational coordinate of the signed reference alone suffices. -/
theorem at_five :
    Nat.Prime 5 ∧ 5 ≤ (5 : ℕ) ∧ Fintype.card (Axis 5) = 10 ∧
    (∀ i c, seed 5 i c * conj (seed 5 i c) = 1) ∧
    (∀ i c, (seed 5 i c)^10 = 1) ∧
    (∀ i k, (∑ c, seed 5 i c * conj (seed 5 k c)) =
      if i = k then ((10 : ℕ) : ℂ) else 0) ∧
    full Complex.ofRealHom (seed 5) = 29 ∧
    full (Rat.castHom ℂ) (seed 5) = 24 ∧
    atOrigin (seed 5) = (10,5) ∧
    atOrigin (seed 5) ≠ atOrigin reference ∧
    atOrigin (seed 5) ≠ atOrigin board ∧
    (atOrigin reference).2 = 0 ∧ atOrigin board = (0,0) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨n,u,p,g,e,j,_,m⟩ := numbered.1 5 (by decide)
  have e4 : full Complex.ofRealHom (seed 5) = (9*5-3)/2 + gamma 4 := e
  rw [zero_slot.2.1] at e4
  exact ⟨by decide, by decide, n, u, p, g, e4, j, m rfl,
    answer.2.1, answer.2.2, signed_second, Ten.section_five⟩

end BHT10Inversion.Examples.Solution
