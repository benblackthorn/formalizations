module

public import ConductorDescent.Applications.ShortAngles

/-!
# Approximation up to inversion

Use one representative of each pair of inverse labels. A small angle
for the representative gives the opposite small angle for its inverse.
-/

public section

namespace ConductorDescent

/-- Select a label from a nonempty finite set, using one on the empty set. -/
@[expose]
noncomputable def pickLabel (T : Finset ℂ) : ℂ :=
  if h : T.Nonempty then h.choose else 1

/-- Choose one label from its pair with its inverse. -/
@[expose]
noncomputable def orientedLabel (z : ℂ) : ℂ := pickLabel {z, z⁻¹}

/-- The chosen representative is either the label itself or its inverse. -/
theorem oriented_choice (z : ℂ) : orientedLabel z = z ∨ orientedLabel z = z⁻¹ := by
  have hn : ({z, z⁻¹} : Finset ℂ).Nonempty := ⟨z, by simp⟩
  have hm : orientedLabel z ∈ ({z, z⁻¹} : Finset ℂ) := by
    rw [orientedLabel, pickLabel, dite_eq_left hn]
    exact hn.choose_spec
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hm

/-- Orienting a label and its inverse gives the same representative. -/
theorem oriented_inv (z : ℂ) : orientedLabel z⁻¹ = orientedLabel z := by
  rw [orientedLabel, orientedLabel, inv_inv, Finset.pair_comm]

/-- The identity always represents itself. -/
theorem oriented_one : orientedLabel 1 = 1 := by
  simpa only [inv_one, or_self] using oriented_choice 1

private theorem turn_neg (x : ℝ) : turn (-x) = (turn x)⁻¹ := by
  rw [← zero_sub, turn_sub, turn_zero, one_div]

/-- It suffices to approximate the nonidentity labels up to inversion. -/
theorem oriented_short_angles {S : Finset ℂ} {r : ℕ}
    (hc : ((S.image orientedLabel).erase 1).card ≤ r) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 4 ^ r ∧ ∃ h : ℂ → ℝ, ShortAngles S d h := by
  obtain ⟨d, hd, hl, h, ha⟩ := short_angles _ hc
  let g (z : ℂ) := if orientedLabel z = z then h z else -h z⁻¹
  refine ⟨d, hd, hl, g, ?_, ?_⟩
  · simp only [g, oriented_one, ite_true, ha.1]
  intro z hz
  have hm := Finset.mem_image_of_mem orientedLabel hz
  by_cases he : orientedLabel z = z
  · rw [he] at hm
    simpa only [g, ite_eq_left he] using ha.2 z hm
  · have hi := (oriented_choice z).resolve_left he
    rw [hi] at hm
    obtain ⟨hs, ht⟩ := ha.2 z⁻¹ hm
    simp only [g, ite_eq_right he, abs_neg, hs, true_and]
    intro hn
    rw [turn_neg, ht (by rw [norm_inv, hn, inv_one]), inv_pow, inv_inv]

end ConductorDescent
