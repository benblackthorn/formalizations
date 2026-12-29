module

public import Cyc22PaleySevenFourTerminal
public import Cyc22PaleySevenFiveCount
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace AdjFold

/-- Both filters keep the same labelled ordered masks; the 6+1
subfamily is precisely the part excluded by Input.seven. -/
theorem seven_exhaust (q : C22ProjectiveRoot) {p : Masks}
    (hp : p ∈ positiveSites q 7 8) :
    majority p.1 = 6 ∨ majority p.1 = 5 ∨ majority p.1 = 4 := by
  obtain ⟨U,V⟩ := p
  change majority U = 6 ∨ majority U = 5 ∨ majority U = 4
  rcases SevenField.shapes hp with h|h|h
  · exact .inl h.1
  · exact .inr (.inl h.1)
  · exact .inr (.inr h.1)

theorem seven_residual (q : C22ProjectiveRoot) :
    ((positiveSites q 7 8).filter fun p => ¬ majority p.1 = 6).card = 3 * 12100 := by
  let R := (positiveSites q 7 8).filter fun p => ¬ majority p.1 = 6
  have h₄ : (R.filter fun p => majority p.1 = 4) =
      ((positiveSites q 7 8).filter fun p => majority p.1 = 4) := by
    ext p
    simp only [R,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hp,h⟩
      exact ⟨⟨hp,by omega⟩,h⟩
  have h₅ : (R.filter fun p => ¬ majority p.1 = 4) =
      ((positiveSites q 7 8).filter fun p => majority p.1 = 5) := by
    ext p
    simp only [R,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp,h₆⟩,h⟩
      have hm := seven_exhaust q hp
      exact ⟨hp,by omega⟩
    · rintro ⟨hp,h⟩
      exact ⟨⟨hp,by omega⟩,by omega⟩
  have he := Finset.card_filter_add_card_filter_not (s := R) (fun p => majority p.1 = 4)
  rw [h₄,h₅,SevenField.FourRow.majority_four_count,SevenField.majority_five_count] at he
  exact he.symm

theorem seven_ordered (q : C22ProjectiveRoot) : (positiveSites q 7 8).card = 79860 := by
  have he := Finset.card_filter_add_card_filter_not
    (s := positiveSites q 7 8) (fun p => majority p.1 = 6)
  rw [SevenField.majority_six_count,seven_residual] at he
  exact he.symm

end AdjFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
