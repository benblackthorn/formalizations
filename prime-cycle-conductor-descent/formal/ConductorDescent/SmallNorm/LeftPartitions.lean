module

public import ConductorDescent.SmallNorm.TenNumbers
import ConductorDescent.SmallNorm.ExteriorPentagons

/-!
# Checking the vanishing row at order ten

Every partition of every word of the first row enters the crossing
test. Only twelve crossing classes require the lag calculation.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

private theorem mixed_test : ∀ x r, LeftTest (mixed x) r := by
  intro x
  fin_cases x <;> unfold LeftTest <;> decide +kernel

private theorem equal_pentagons : ∀ r, LeftTest (paired 0) r := by
  intro r
  fin_cases r <;> unfold LeftTest <;> decide +kernel

private theorem one_to_five (x : Fin 5) :
    ∀ r, LeftTest (paired ⟨x.val + 1, by omega⟩) r := by
  fin_cases x <;> unfold LeftTest <;> decide +kernel

private theorem six_to_ten (x : Fin 5) :
    ∀ r, LeftTest (paired ⟨x.val + 6, by omega⟩) r := by
  fin_cases x <;> unfold LeftTest <;> decide +kernel

private theorem eleven_to_fifteen (x : Fin 5) :
    ∀ r, LeftTest (paired ⟨x.val + 11, by omega⟩) r := by
  fin_cases x <;> unfold LeftTest <;> decide +kernel

private theorem sixteen_to_twenty (x : Fin 5) :
    ∀ r, LeftTest (paired ⟨x.val + 16, by omega⟩) r := by
  fin_cases x <;> unfold LeftTest <;> decide +kernel

private theorem paired_test (x : Fin 22) (r : Fin 126) : LeftTest (paired x) r := by
  by_cases z : x.val = 0
  · rw [show x = 0 from Fin.ext z]
    exact equal_pentagons r
  by_cases ext : x.val = 21
  · rw [show x = 21 from Fin.ext ext]
    exact exterior_pentagons r
  by_cases h6 : x.val < 6
  · rw [show x = ⟨x.val - 1 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact one_to_five ⟨x.val - 1, by omega⟩ r
  by_cases h11 : x.val < 11
  · rw [show x = ⟨x.val - 6 + 6, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact six_to_ten ⟨x.val - 6, by omega⟩ r
  by_cases h16 : x.val < 16
  · rw [show x = ⟨x.val - 11 + 11, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact eleven_to_fifteen ⟨x.val - 11, by omega⟩ r
  rw [show x = ⟨x.val - 16 + 16, by omega⟩ from Fin.ext (by dsimp; omega)]
  exact sixteen_to_twenty ⟨x.val - 16, by omega⟩ r

theorem left_test {W : Word} (h : First W) (r : Fin 126) : LeftTest W r := by
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact mixed_test x r
  · exact paired_test x r

end ConductorDescent.SmallNorm.Time.Ten
