module

public import ConductorDescent.Applications.AngleWitness
public import ConductorDescent.Applications.DilationSupport

/-!
# Signed residues of the fifth-power labels

Use any primitive 125th root that occurs among the labels as the
generator. A label up to inversion becomes an integer from 1 to 62,
apart from the identity, which is omitted.
-/

public section

namespace ConductorDescent.AngleTests

/-- Occupied nonidentity classes as the smaller of two opposite residues. -/
noncomputable abbrev support (ζ : ℂ) (S : Finset ℂ) : Finset ℕ :=
  Dilation.classes 125 ζ S

variable {ζ : ℂ} {S : Finset ℂ}

theorem mem_bounds {i : ℕ} (hi : i ∈ support ζ S) : 0 < i ∧ i < 63 := by
  have h := Dilation.class_bounds hi
  omega

theorem one_mem (h : ζ ∈ S) : 1 ∈ support ζ S :=
  Dilation.class_one (by decide) h

private theorem opposite (hζ : IsPrimitiveRoot ζ 125) {i : ℕ} (hi : i ≤ 125) :
    ζ ^ (125 - i) = (ζ ^ i)⁻¹ := by
  rw [pow_sub₀ _ (hζ.ne_zero (by decide)) hi, hζ.pow_eq_one, one_mul]

theorem radius_class (hζ : IsPrimitiveRoot ζ 125) (i : ℕ) :
    orientedLabel (ζ ^ radius i) = orientedLabel (ζ ^ i) := by
  unfold radius
  rw [pow_eq_pow_mod i hζ.pow_eq_one]
  have hi := Nat.mod_lt i (by decide : 0 < 125)
  rcases le_total (i % 125) (125 - i % 125) with h | h
  · rw [min_eq_left h]
  rw [min_eq_right h, opposite hζ hi.le, oriented_inv]

theorem radius_mem (hζ : IsPrimitiveRoot ζ 125) {i : ℕ}
    (hi : ζ ^ i ∈ S) (he : ζ ^ i ≠ 1) : radius i ∈ support ζ S := by
  have hn : i % 125 ≠ 0 := fun h => he (by
    rw [pow_eq_pow_mod i hζ.pow_eq_one, h, pow_zero])
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩
  · unfold radius
    omega
  rw [radius_class hζ]
  exact Finset.mem_image_of_mem _ hi

theorem support_le (hζ : IsPrimitiveRoot ζ 125) (S : Finset ℂ) :
    (support ζ S).card ≤ ((S.image orientedLabel).erase 1).card :=
  Dilation.classes_le (by decide) hζ S

end ConductorDescent.AngleTests
