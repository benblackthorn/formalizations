module

public import ConductorDescent.Applications.SharpData
import ConductorDescent.Applications.RootPowers
import ConductorDescent.Applications.CycleOccurrences

/-!
# Numbering labels and counting slots

Work in a fixed generator of order 25. A list of slot digits
gives the exact label counts on the completed row and hence
the exact counts at physical sites.
-/

public section

namespace ConductorDescent.SharpData

/-- The phase represented by a digit. -/
@[expose]
noncomputable def phase (ζ : ℂ) (i : Fin 25) : ℂ := ζ ^ i.val

variable {ζ : ℂ} {W : CyclicTime 24 → ℂ} {u : Fin 5 → Fin 25}

theorem phase_injective (hζ : IsPrimitiveRoot ζ 25) : Function.Injective (phase ζ) :=
  fun i j h => Fin.ext (hζ.pow_inj i.isLt j.isLt h)

theorem phase_zero (ζ : ℂ) : phase ζ 0 = 1 := pow_zero _

theorem phase_nonzero (hζ : IsPrimitiveRoot ζ 25) {i : Fin 25} (hi : i ≠ 0) :
    phase ζ i ≠ 1 := fun h => hi (phase_injective hζ (h.trans (phase_zero _).symm))

theorem phase_add (hζ : IsPrimitiveRoot ζ 25) (i j : Fin 25) :
    phase ζ (i + j) = phase ζ i * phase ζ j := by
  rw [phase, phase, phase, Fin.val_add, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add]

theorem phase_neg (hζ : IsPrimitiveRoot ζ 25) (i : Fin 25) :
    phase ζ (-i) = (phase ζ i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← phase_add hζ, neg_add_cancel, phase_zero]

theorem of_slots (hζ : IsPrimitiveRoot ζ 25) (hw : IsRow 125 W)
    (s : CycleSlots (completedRow W) 5 5) :
    ∃ u : Fin 5 → Fin 25, ∀ j, s.label j = phase ζ (u j) := by
  refine row_exponents hζ ?_
  intro i
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter
    fun x => s.slot x = i).card by rw [s.five]; decide)
  change s.label i ^ 25 = 1
  rw [← (Finset.mem_filter.mp hx).2, ← s.value, ← pow_mul]
  cases x with
  | none => exact one_pow _
  | some x => exact hw x

variable {s : CycleSlots (completedRow W) 5 5}

theorem slots_count (hζ : IsPrimitiveRoot ζ 25) (hu : ∀ j, s.label j = phase ζ (u j))
    (i : Fin 25) :
    occurrences (fun x => completedRow W x ^ 5) (phase ζ i) = 5 * count u i := by
  let C := Finset.univ.filter fun j => u j = i
  have he := Finset.sum_card_fiberwise_eq_card_filter Finset.univ C s.slot
  simp only [s.five, Finset.sum_const, smul_eq_mul] at he
  rw [Nat.mul_comm 5, show count u i = C.card from rfl, he]
  simp only [occurrences, C, s.value, hu, (phase_injective hζ).eq_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]

theorem physical_count (hζ : IsPrimitiveRoot ζ 25) (hu : ∀ j, s.label j = phase ζ (u j))
    (i : Fin 25) :
    occurrences (fifthWord W) (phase ζ i) + (if i = 0 then 1 else 0) = 5 * count u i := by
  have he := slots_count hζ hu i
  rw [occurrences_sum, Fintype.sum_option] at he
  rw [occurrences_sum, add_comm]
  have hi : (1 : ℂ) = phase ζ i ↔ i = 0 := by
    rw [← phase_zero ζ, (phase_injective hζ).eq_iff, eq_comm]
  simpa only [completedRow, Option.elim_none, Option.elim_some, one_pow, hi, fifthWord]
    using! he

theorem phase_label (hζ : IsPrimitiveRoot ζ 25) (hu : ∀ j, s.label j = phase ζ (u j))
    (i : Fin 25) : phase ζ i ∈ labels W ↔ i ∈ support u := by
  have ha : phase ζ i ∈ labels W ↔
      0 < occurrences (fun x => completedRow W x ^ 5) (phase ζ i) := by
    simp only [labels, Finset.mem_image, occurrences, Finset.card_pos, Finset.Nonempty,
      Finset.mem_filter]
  have hb : i ∈ support u ↔ 0 < count u i := by
    simp only [support, Finset.mem_image, count, Finset.card_pos, Finset.Nonempty,
      Finset.mem_filter]
  rw [ha, hb, slots_count hζ hu]
  omega

theorem phase_digits (hζ : IsPrimitiveRoot ζ 25) (hu : ∀ j, s.label j = phase ζ (u j)) :
    Dilation.digits 25 ζ (labels W) = (support u).image Fin.val := by
  ext i
  constructor
  · intro h
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp h
    let d : Fin 25 := ⟨i, Finset.mem_range.mp hi⟩
    exact Finset.mem_image.mpr ⟨d, (phase_label hζ hu d).mp he, rfl⟩
  intro h
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr d.isLt, (phase_label hζ hu d).mpr hd⟩

end ConductorDescent.SharpData
