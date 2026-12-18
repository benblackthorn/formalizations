module

public import ConductorDescent.Applications.SharpMap
import ConductorDescent.Applications.SignedPairs
import ConductorDescent.Applications.RepeatedIncidences
import ConductorDescent.Applications.LiftObstruction
import ConductorDescent.Applications.PowerLabels
import ConductorDescent.Applications.FiveAngles

/-!
# The pattern test on five slots

For a putative impure pair the four signed nonidentity classes
each occupy two slots. The identity occupies one slot in each row.
The lift obstruction now uses only the two lists of five digits.
-/

public section

namespace ConductorDescent.SharpData

variable {ζ : ℂ} {W A B : CyclicTime 24 → ℂ} {u v : Fin 5 → Fin 25}
    {s : CycleSlots (completedRow A) 5 5} {r : CycleSlots (completedRow B) 5 5}

theorem union_label (hζ : IsPrimitiveRoot ζ 25)
    (hu : ∀ j, s.label j = phase ζ (u j)) (hv : ∀ j, r.label j = phase ζ (v j))
    (i : Fin 25) :
    phase ζ i ∈ labels A ∪ labels B ↔ i ∈ support u ∪ support v := by
  rw [Finset.mem_union, Finset.mem_union, phase_label hζ hu, phase_label hζ hv]

private theorem one_zero (hζ : IsPrimitiveRoot ζ 25) (hw : ColorShape W)
    {t : CycleSlots (completedRow W) 5 5} (hu : ∀ j, t.label j = phase ζ (u j)) :
    count u 0 = 1 := by
  have h := physical_count hζ hu 0
  rw [phase_zero, hw.marked, ite_eq_left rfl] at h
  omega

private theorem pool (hζ : IsPrimitiveRoot ζ 25)
    (hu : ∀ j, s.label j = phase ζ (u j)) (hv : ∀ j, r.label j = phase ζ (v j))
    (i : Fin 25) :
    occurrences (fun x => augmented A B x ^ 5) (phase ζ i) =
      5 * count u i + 5 * count v i := by
  rw [← slots_count hζ hu, ← slots_count hζ hv]
  simp only [occurrences_sum, Fintype.sum_sum_type]
  rfl

private theorem signed_count (hζ : IsPrimitiveRoot ζ 25)
    (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24)) (hs : SharpPair A B)
    (hu : ∀ j, s.label j = phase ζ (u j)) (hv : ∀ j, r.label j = phase ζ (v j))
    (i : Fin 25) (hi : i ∈ support u ∪ support v) (hn : i ≠ 0) :
    signedCount u v i = 2 := by
  have hm := (union_label hζ hu hv _).mpr hi
  have he := inverse_ne_of_power (n := 2)
    (powers_of_labels (m := 25) hp.1.1 hp.1.2.1 _ hm) (phase_nonzero hζ hn)
  have hc := hs.2.1 _ (Finset.mem_image_of_mem _ hm)
  change occurrences (orientedLabel ∘ fun x => augmented A B x ^ 5)
    (orientedLabel (phase ζ i)) = 10 at hc
  rw [counted_class _ he, ← phase_neg hζ, pool hζ hu hv, pool hζ hu hv] at hc
  unfold signedCount
  omega

theorem pattern (hζ : IsPrimitiveRoot ζ 25) (hz : ζ ∈ labels A ∪ labels B)
    (hb : normalizedPairs 25 (CyclicTime 24) ⊆ normalizedPairs 5 (CyclicTime 24))
    (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24))
    (hn : (A, B) ∉ normalizedPairs 5 (CyclicTime 24)) (hs : SharpPair A B)
    (ht : SplitPair 5 A B)
    (hu : ∀ j, s.label j = phase ζ (u j)) (hv : ∀ j, r.label j = phase ζ (v j)) :
    Pattern u v := by
  refine ⟨one_zero hζ (hs.shape hp (Or.inl rfl)) hu,
    one_zero hζ (hs.shape hp (Or.inr rfl)) hv, ?_, signed_count hζ hp hs hu hv, ?_, ?_⟩
  · rw [← union_label hζ hu hv, show phase ζ 1 = ζ from pow_one _]
    exact hz
  · intro d hd
    rw [← slot_bin hζ hu, ← slot_bin hζ hv]
    exact repeated_incidences ht s r (phase_nonzero hζ hd)
  rw [← phase_digits hζ hu, ← phase_digits hζ hv]
  exact no_row_lift hb hp hn hζ

end ConductorDescent.SharpData
