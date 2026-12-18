module

public import ConductorDescent.Applications.SharedRegion
import ConductorDescent.Applications.SharedRange30
import ConductorDescent.Applications.SharedRange31
import ConductorDescent.Applications.SharedRange10
import ConductorDescent.Applications.SharedRange26
import ConductorDescent.Applications.SharedRange16
import ConductorDescent.Applications.SharedRange06

/-!
# The complete ordered support list

The checked endpoint identities separate the ordinary and
fixed supports. At fixed positions reflection leaves one choice
of lower size for a singleton and two choices for a triple.
-/

public section

namespace ConductorDescent.SharedSigns

open Triples

private theorem ordinary (k : ℕ) (hk : k ≤ 5) : Complete 6 k := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨22234, 405, by decide +kernel, interval_0_6⟩
  · exact .inr ⟨1018, 213, by decide +kernel, interval_1_6⟩
  · exact .inr ⟨924, 47, by decide +kernel, interval_2_6⟩
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  exact .inl (by decide +kernel)

theorem complete (j k : ℕ) (hk : k ≤ 5) (hj : j = 6 ∨ 2 * j ≤ k) : Complete j k := by
  rcases hj with rfl | hj
  · exact ordinary k hk
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show j = 0 by omega]
    exact .inl (by decide +kernel)
  · rw [show j = 0 by omega]
    exact .inr ⟨1444, 10395, by decide +kernel, interval_1_0⟩
  · left
    rw [positions, ite_eq_right (by omega)]
    decide +kernel
  · have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · exact .inr ⟨0, 462, by decide +kernel, interval_3_0⟩
    exact .inr ⟨0, 462, by decide +kernel, interval_3_1⟩
  · left
    rw [positions, ite_eq_right (by omega)]
    decide +kernel
  left
  rw [positions, ite_eq_right (by omega)]
  decide +kernel

end ConductorDescent.SharedSigns
