module

import ConductorDescent.Applications.CensusRowsOne
public import ConductorDescent.Applications.CensusRowsTwo
import ConductorDescent.Applications.CensusRowsThree
import ConductorDescent.Applications.CensusRowsFour

/-!
# Combining the thirty-four checks

The class invariants in the table are distinct. The numbers of
ordered rotation keys in its rows add to 704.
-/

public section

namespace ConductorDescent.Census

theorem checked (i : Fin 34) : Checked i := by
  have h : i.val / 3 = 0 ∨ i.val / 3 = 1 ∨ i.val / 3 = 2 ∨ i.val / 3 = 3 ∨
      i.val / 3 = 4 ∨ i.val / 3 = 5 ∨ i.val / 3 = 6 ∨ i.val / 3 = 7 ∨
      i.val / 3 = 8 ∨ i.val / 3 = 9 ∨ i.val / 3 = 10 ∨ i.val / 3 = 11 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact check_0 i h
  · exact check_1 i h
  · exact check_2 i h
  · exact check_3 i h
  · exact check_4 i h
  · exact check_5 i h
  · exact check_6 i h
  · exact check_7 i h
  · exact check_8 i h
  · exact check_9 i h
  · exact check_10 i h
  · exact check_11 i h

theorem separate_seeds {i j : Fin 34} (h : classKey (seed i) = classKey (seed j)) : i = j := by
  rw [(checked i).2.2.1, (checked j).2.2.1] at h
  exact (by decide +kernel : ∀ i j : Fin 34, (entry i).2.2.1 = (entry j).2.2.1 → i = j)
    i j h

theorem key_count : (∑ i : Fin 34, (variantKeys (seed i)).card) = 704 := by
  have he (i) := (checked i).2.2.2
  simp_rw [he]
  decide +kernel

end ConductorDescent.Census
