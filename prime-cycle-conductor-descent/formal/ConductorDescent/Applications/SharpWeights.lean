module

public import ConductorDescent.Applications.SharpMap

/-!
# Recovering the energy and congruences from residues

Pass from complex labels to their digits. A label contributes
once to the outer sums, independently of its number of slots.
-/

public section

namespace ConductorDescent.SharpData

/-- Least nonnegative representative modulo five. -/
@[expose]
def residue (a : ℤ) : Fin 5 := (a : ZMod 5)

/-- The time imbalance, reduced modulo five at every digit. -/
@[expose]
noncomputable def signs (ζ : ℂ) (W : CyclicTime 24 → ℂ) (i : Fin 25) : Fin 5 :=
  residue (imbalance (fifthWord W) (phase ζ i))

theorem residue_neg (a : ℤ) : residue (-a) = -residue a := by
  unfold residue
  rw [Int.cast_neg]
  rfl

private theorem residue_cast (a : ℤ) : ((residue a).val : ZMod 5) = a :=
  ZMod.natCast_zmod_val (a : ZMod 5)

private theorem weight_residue (m : ℕ) (a : ℤ) :
    blockWeight m (residue a).val = blockWeight m a := by
  have hr : ((residue a).val : ℤ) = a % 5 := ZMod.val_intCast (n := 5) a
  simp only [blockWeight, hr, Int.emod_emod]

variable {ζ : ℂ} {W : CyclicTime 24 → ℂ} {u : Fin 5 → Fin 25}
    {s : CycleSlots (completedRow W) 5 5}

private theorem physical_support (hζ : IsPrimitiveRoot ζ 25) (hw : ColorShape W)
    (hu : ∀ j, s.label j = phase ζ (u j)) :
    Finset.univ.image (fifthWord W) = (support u).image (phase ζ) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    have he : W x ^ 5 = phase ζ (u (s.slot (some x))) :=
      (s.value (some x)).trans (hu _)
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _), he.symm⟩
  intro hz
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
  have h := (phase_label hζ hu d).mpr hd
  obtain ⟨x, _, he⟩ := Finset.mem_image.mp h
  cases x with
  | some x => exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, he⟩
  | none =>
    rw [← he, show completedRow W none = 1 from rfl, one_pow]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hw.marked]; decide :
      0 < occurrences (fifthWord W) 1)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mp hx⟩

theorem absent_zero (hζ : IsPrimitiveRoot ζ 25)
    (hu : ∀ j, s.label j = phase ζ (u j))
    (i : Fin 25) (hi : i ∉ support u) : signs ζ W i = 0 := by
  have he (x : CyclicTime 24) : fifthWord W x ≠ phase ζ i :=
    fun h => hi ((phase_label hζ hu i).mp
      (Finset.mem_image.mpr ⟨some x, Finset.mem_univ _, h⟩))
  have hb : imbalance (fifthWord W) (phase ζ i) = 0 := by
    exact Finset.sum_eq_zero fun x _ => ite_eq_right (he x)
  rw [signs, hb]
  exact (show ((0 : ℤ) : ZMod 5) = 0 from Int.cast_zero)

private theorem mass_label (hζ : IsPrimitiveRoot ζ 25)
    (hu : ∀ j, s.label j = phase ζ (u j)) (i : Fin 25) :
    mass u i = occurrences (fifthWord W) (phase ζ i) := by
  rw [mass, ← physical_count hζ hu, Nat.add_sub_cancel]

theorem digit_weight (hζ : IsPrimitiveRoot ζ 25) (hw : ColorShape W)
    (hu : ∀ j, s.label j = phase ζ (u j)) :
    weight u (signs ζ W) = rowWeight W := by
  rw [weight, rowWeight, physical_support hζ hw hu, Finset.sum_image (phase_injective hζ).injOn]
  simp only [signs, weight_residue, mass_label hζ hu]

theorem digit_sum (hζ : IsPrimitiveRoot ζ 25) (hw : ColorShape W)
    (hu : ∀ j, s.label j = phase ζ (u j))
    (he : ∑ z ∈ Finset.univ.image (fifthWord W), imbalance (fifthWord W) z = 0) :
    (5 : ℤ) ∣ (∑ i ∈ support u, ((signs ζ W i).val : ℤ)) := by
  rw [physical_support hζ hw hu, Finset.sum_image (phase_injective hζ).injOn] at he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  simp only [Int.cast_sum, Int.cast_natCast, signs, residue_cast]
  rw [← Int.cast_sum, he, Int.cast_zero]

theorem digit_correlation (hζ : IsPrimitiveRoot ζ 25) (hw : ColorShape W)
    (hu : ∀ j, s.label j = phase ζ (u j)) (d : Fin 25) :
    (correlation u (signs ζ W) d : ZMod 5) = parityBin (fifthWord W) (phase ζ d) := by
  rw [correlation, parityBin, physical_support hζ hw hu,
    Finset.sum_image (phase_injective hζ).injOn]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, signs, residue_cast, phase_add hζ]

end ConductorDescent.SharpData
