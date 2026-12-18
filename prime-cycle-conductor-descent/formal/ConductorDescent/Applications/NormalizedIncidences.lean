module

public import ConductorDescent.Applications.SlotBins
import ConductorDescent.Applications.EqualConductors
import ConductorDescent.Applications.SlotDigits
import ConductorDescent.Applications.ThreeIncidences

/-!
# Three incidences at high conductor

The six labels on each row include the marked zero and a unit
modulo twenty-five. Every nonzero difference is absent or occurs
at least three times across the two lists of labels.
-/

public section

namespace ConductorDescent

theorem normalized_incidences {n : ℕ} {A B : CyclicTime 29 → ℂ}
    (h : (A, B) ∈ normalizedPairs (5 ^ (n + 3)) (CyclicTime 29))
    (hc : rowConductor A = 5 ^ (n + 3)) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 25) :
    ∃ (s : CycleSlots (completedRow A) (5 ^ (n + 1)) 6)
      (r : CycleSlots (completedRow B) (5 ^ (n + 1)) 6) (u v : Fin 6 → Fin 25),
      (∀ i, s.label i = ζ ^ (u i).val) ∧ (∀ i, r.label i = ζ ^ (v i).val) ∧
      u (s.slot none) = 0 ∧ v (r.slot none) = 0 ∧
      (∃ i, ¬ 5 ∣ (u i).val) ∧ (∃ i, ¬ 5 ∣ (v i).val) ∧
      ∀ d, d ≠ 0 → slotBin u d + slotBin v d = 0 ∨ 3 ≤ slotBin u d + slotBin v d := by
  obtain ⟨_, _, _, ha, hb, _⟩ := common_power_at_twenty_nine h
  have hp := split_of_normalized (r := 6) (n := n + 2) (by simp [CyclicTime, ZMod.card]) h
  have hl : 5 ∣ 5 ^ (n + 1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  obtain ⟨s⟩ := cycle_slots hp.2.2.1 hl
  obtain ⟨r⟩ := cycle_slots hp.2.2.2.1 hl
  obtain ⟨u, hu, hu₀, hu₁⟩ := slot_digits hζ h.1.1 hc s
  obtain ⟨v, hv, hv₀, hv₁⟩ := slot_digits hζ h.1.2.1 (hb.trans (ha.symm.trans hc)) r
  refine ⟨s, r, u, v, hu, hv, hu₀, hv₀, hu₁, hv₁, fun d hd => ?_⟩
  have hz : ζ ^ d.val ≠ 1 := fun he =>
    hd (Fin.ext (hζ.pow_inj d.isLt (Fin.isLt 0) (he.trans (pow_zero ζ).symm)))
  rw [← slot_bin hζ hu, ← slot_bin hζ hv]
  exact three_incidences hp hl s r hz

end ConductorDescent
