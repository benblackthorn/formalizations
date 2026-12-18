module

public import ConductorDescent.Applications.SharpWeights
public import ConductorDescent.Applications.SharpPattern
import ConductorDescent.Applications.ParityTest

/-!
# The order-two test in digits

The product of time signs couples single slots even across
opposite orientations. Reduce that coupling, the energy table
and the ratio tests to the same five residues.
-/

public section

namespace ConductorDescent.SharpData

variable {ζ : ℂ} {A B : CyclicTime 24 → ℂ} {u v : Fin 5 → Fin 25}
    {s : CycleSlots (completedRow A) 5 5} {r : CycleSlots (completedRow B) 5 5}

private theorem single (hζ : IsPrimitiveRoot ζ 25)
    (hu : ∀ j, s.label j = phase ζ (u j)) (hv : ∀ j, r.label j = phase ζ (v j))
    {d : Fin 25} (hd : d ≠ 0) {q : Slot}
    (h : entry (count u) (count v) q d = 1) : q.Single A B (phase ζ d) := by
  have hn : -d ≠ 0 := neg_ne_zero.mpr hd
  have ht {W : CyclicTime 24 → ℂ} {t : CycleSlots (completedRow W) 5 5}
      {w : Fin 5 → Fin 25} (hw : ∀ j, t.label j = phase ζ (w j))
      {i : Fin 25} (hi : i ≠ 0) (hc : count w i = 1) :
      occurrences (fifthWord W) (phase ζ i) = 5 := by
    have he := physical_count hζ hw i
    rw [ite_eq_right hi, hc] at he
    omega
  rcases q with ⟨(_ | _), (_ | _)⟩
  · simpa only [phase_neg hζ] using! ht hv hn h
  · exact ht hv hd h
  · simpa only [phase_neg hζ] using! ht hu hn h
  exact ht hu hd h

private theorem marked_bias (hζ : IsPrimitiveRoot ζ 25) (A B : CyclicTime 24 → ℂ)
    (q : Slot) (d : Fin 25) :
    entry (signs ζ A) (signs ζ B) q d = residue (q.bias A B (phase ζ d)) := by
  rcases q with ⟨(_ | _), (_ | _)⟩ <;>
    simp [entry, signs, Slot.bias, Slot.word, Slot.turn, phase_neg hζ]

theorem parity (hζ : IsPrimitiveRoot ζ 25)
    (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24)) (hs : SharpPair A B)
    (hu : ∀ j, s.label j = phase ζ (u j)) (hv : ∀ j, r.label j = phase ζ (v j)) :
    Parity u v (signs ζ A) (signs ζ B) := by
  have ha := hs.shape hp (Or.inl rfl)
  have hb := hs.shape hp (Or.inr rfl)
  obtain ⟨hx, hy, he, hd, ht⟩ := hs.parity_test hp
  refine ⟨absent_zero hζ hu, absent_zero hζ hv, digit_sum hζ ha hu hx,
    digit_sum hζ hb hv hy, ?_, ?_, ?_⟩
  · rw [digit_weight hζ ha hu, digit_weight hζ hb hv, he]
  · intro d hn
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    rw [Int.cast_add, digit_correlation hζ ha hu, digit_correlation hζ hb hv, ← Int.cast_add]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr (hd _ (phase_nonzero hζ hn))
  intro d hm hn q t hq ht'
  have h := ht _ ((union_label hζ hu hv d).mpr hm) (phase_nonzero hζ hn)
    q t (single hζ hu hv hn hq) (single hζ hu hv hn ht')
  rw [marked_bias hζ, marked_bias hζ]
  rcases h with h | h
  · exact Or.inl (congrArg residue h)
  exact Or.inr ((congrArg residue h).trans (residue_neg _))

end ConductorDescent.SharpData
