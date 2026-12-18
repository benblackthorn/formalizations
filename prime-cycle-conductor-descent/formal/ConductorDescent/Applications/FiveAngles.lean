module

public import ConductorDescent.Applications.LabelBound
import ConductorDescent.Applications.MarkedIncidences
import ConductorDescent.Applications.OrientedRelation

/-!
# A bound of 512 at length twenty-nine

Four nonidentity classes require only 256 boxes. With five classes,
a third incidence gives a relation avoiding the marked slots. The
diagonal cut then bounds the required number of boxes by 512.
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 29 → ℂ}

theorem inverse_ne_of_power {z : ℂ} {n : ℕ} (hp : z ^ 5 ^ n = 1) (hz : z ≠ 1) :
    z ≠ z⁻¹ := by
  have hn : z ≠ 0 := fun e => by
    rw [e, zero_pow (by positivity)] at hp
    exact zero_ne_one hp
  intro he
  apply hz
  refine (pow_eq_one_iff_of_coprime ((by decide : Nat.Coprime 5 2).pow_left n)).mp ⟨hp, ?_⟩
  rw [sq, ← mul_inv_cancel₀ hn, ← he]

/-- Simultaneous approximation at length 29 over powers of five. -/
theorem SplitPair.five_angles (hp : SplitPair 6 A B) {n : ℕ}
    (hw : ∀ z ∈ labels A ∪ labels B, z ^ 5 ^ n = 1) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 512 ∧ ∃ h : ℂ → ℝ, ShortAngles (labels A ∪ labels B) d h := by
  let T := ((labels A ∪ labels B).image orientedLabel).erase 1
  have hb : T.card ≤ 5 := hp.label_bound (by decide)
  by_cases hs : T.card ≤ 4
  · obtain ⟨d, hd, hl, h⟩ := oriented_short_angles hs
    exact ⟨d, hd, hl.trans (by decide), h⟩
  have hc : T.card = 5 := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨h₁, h₂⟩ := Finset.mem_erase.mp hu
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h₂
  have hz' : z ≠ 1 := fun h => h₁ (by rw [h, oriented_one])
  have hv := hw _ hz
  have hi := inverse_ne_of_power hv hz'
  obtain ⟨x, hx, y, hy, gx, gy, he⟩ := internal_relation hp hc hz hi
  have hn (w : ℂ) (h : w ∈ labels A ∪ labels B) : ‖w‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (hw _ h) (by positivity)
  have gz : z ^ 3 ≠ 1 := fun e => hz' ((pow_eq_one_iff_of_coprime
    ((by decide : Nat.Coprime 5 3).pow_left n)).mp ⟨hv, e⟩)
  exact related_angles (b := 4) hb hn hx hy hz gx gy gz he

end ConductorDescent
