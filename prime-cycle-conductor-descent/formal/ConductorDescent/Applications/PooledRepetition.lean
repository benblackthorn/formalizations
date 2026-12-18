module

public import ConductorDescent.Applications.PooledAdmissible
public import ConductorDescent.Applications.PooledFits
import ConductorDescent.Applications.SignedPairs
import ConductorDescent.Applications.SignedMultiplicity
import ConductorDescent.Applications.CycleOccurrences

/-!
# At least two slots per occupied signed class

The marked occurrences count in the completed rows. The position
moment gives at least ten occurrences per occupied class up to inversion.
Dividing by five gives the bound used in the slot table.
-/

public section

namespace ConductorDescent.Pooled

variable {A B : CyclicTime 29 → ℂ} {ζ : ℂ} {u v : Word}

theorem complete_count (hζ : IsPrimitiveRoot ζ 25) (ha : MarkedRow A 5 ζ u) (i : Fin 25) :
    occurrences (fun x => completedRow A x ^ 5) (SharpData.phase ζ i) =
      5 * number u i.val := by
  obtain ⟨s, hs⟩ := ha
  let C := Finset.univ.filter fun j => u j = i
  have he := Finset.sum_card_fiberwise_eq_card_filter Finset.univ C s.slot
  simp only [s.five, Finset.sum_const, smul_eq_mul] at he
  rw [number_val, Nat.mul_comm 5]
  change _ = C.card * 5
  rw [he]
  simp only [occurrences, C, s.value, hs, (SharpData.phase_injective hζ).eq_iff,
    Finset.mem_filter, Finset.mem_univ, true_and]

theorem marked_zero (hζ : IsPrimitiveRoot ζ 25) (ha : MarkedRow A 5 ζ u) :
    0 < number u 0 := by
  have hc := complete_count hζ ha 0
  rw [SharpData.phase_zero] at hc
  have hn : 0 < occurrences (fun x => completedRow A x ^ 5) 1 :=
    Finset.card_pos.mpr ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_pow _⟩⟩
  change _ = 5 * number u 0 at hc
  omega

private theorem joint_count (p : Presentation A B ζ u v) (i : Fin 25) :
    occurrences (fun x => augmented A B x ^ 5) (SharpData.phase ζ i) =
      5 * number u i.val + 5 * number v i.val := by
  rw [← complete_count p.root p.left, ← complete_count p.root p.right]
  simp only [occurrences_sum, Fintype.sum_sum_type]
  rfl

private theorem positive_count {i : ℕ} (hi : i ∈ classes u v) :
    0 < number u i + number v i + (number u (25 - i) + number v (25 - i)) := by
  obtain ⟨_, he⟩ := Finset.mem_erase.mp hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
  have hb := union_lt hj
  rw [Finset.mem_union, ← number_pos, ← number_pos] at hj
  by_cases hl : j ≤ 12
  · rw [show ab j = j by unfold ab; omega]
    omega
  rw [show 25 - ab j = j by unfold ab; omega]
  omega

private theorem twice_of_ten (p : Presentation A B ζ u v) {i : ℕ} (hi : i ∈ classes u v) :
    2 ≤ pair (quantity u v) 0 i + pair (quantity u v) 1 i := by
  obtain ⟨ha, hb⟩ := class_bound hi
  let j : Fin 25 := ⟨i, by omega⟩
  have hn : (-j).val = 25 - i := by
    have he : j ≠ 0 := fun h => ha.ne' (congrArg Fin.val h)
    rw [Fin.val_neg, ite_eq_right he]
  have hz : SharpData.phase ζ j ≠ (SharpData.phase ζ j)⁻¹ := by
    rw [← SharpData.phase_neg p.root, (SharpData.phase_injective p.root).ne_iff]
    intro he
    have := congrArg Fin.val he
    change i = (-j).val at this
    omega
  let W x := augmented A B x ^ 5
  have hc := counted_class W hz
  rw [← SharpData.phase_neg p.root, joint_count p, joint_count p, hn] at hc
  have hw : 0 < occurrences (orientedLabel ∘ W) (orientedLabel (SharpData.phase ζ j)) := by
    rw [hc]
    have := positive_count hi
    dsimp only [j]
    omega
  obtain ⟨a, ha'⟩ := Finset.card_pos.mp hw
  have he : orientedLabel (augmented A B a ^ 5) = orientedLabel (SharpData.phase ζ j) :=
    (Finset.mem_filter.mp ha').2
  have hh := p.split.ten_sites a
  rw [he] at hh
  change 10 ≤ occurrences (orientedLabel ∘ W) (orientedLabel (SharpData.phase ζ j)) at hh
  rw [hc] at hh
  change 2 ≤ number u i + number u (25 - i) + (number v i + number v (25 - i))
  dsimp only [j] at hh
  omega

theorem Presentation.repeated (p : Presentation A B ζ u v) : Repeated u v :=
  ⟨fun _ hr => marked_zero p.root (p.select hr).left, fun _ => twice_of_ten p⟩

end ConductorDescent.Pooled
