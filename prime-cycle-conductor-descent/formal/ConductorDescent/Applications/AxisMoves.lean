module

public import ConductorDescent.Applications.AxisSizes
import ConductorDescent.Applications.TranslatedSingles

/-!
# A forced translation on a progression

Each pair of isolated singleton labels gives a nonzero time
translation, visible as multiplication by the corresponding
character on the block spectra.
-/

public section

namespace ConductorDescent.Progression

open BinaryOverlap

/-- A time translation from the negative to the positive digit. -/
@[expose]
def Shift (A : CyclicTime 29 → ℂ) (ζ : ℂ) (i : Fin 25) (τ : ZMod 29) : Prop :=
  (maskAt A ζ (-i)).image (fun x => x + τ) = maskAt A ζ i

variable {A B : CyclicTime 29 → ℂ} {ζ : ℂ} {s i : Fin 25} {τ : ZMod 29}

private theorem shift_opposite (hp : SplitPair 6 A B) (hζ : IsPrimitiveRoot ζ 25)
    (hb : OnAxis B ζ (7 * s)) (hi : i ≠ 0) (hn : -i ≠ i)
    (hu : -i ∉ axis (7 * s)) (hv : i ∉ axis (7 * s))
    (hc : (maskAt A ζ (-i)).card = 5 ∧ (maskAt A ζ i).card = 5) :
    ∃ τ : ZMod 29, τ ≠ 0 ∧ Shift A ζ i τ := by
  have he : (SharpData.phase ζ (-i))⁻¹ = SharpData.phase ζ i := by
    rw [SharpData.phase_neg hζ, inv_inv]
  have hz := SharpData.phase_nonzero hζ (neg_ne_zero.mpr hi)
  have hd : SharpData.phase ζ (-i) ≠ (SharpData.phase ζ (-i))⁻¹ := by
    rw [he]
    exact (SharpData.phase_injective hζ).ne hn
  have ht := translated_singles hp hz hd hc.1 (by rw [he]; exact hc.2)
    (SharpData.missing_digit hζ hb hu) (by rw [he]; exact SharpData.missing_digit hζ hb hv)
  rw [he] at ht
  exact ht

theorem shifts (hp : SplitPair 6 A B) (hζ : IsPrimitiveRoot ζ 25)
    (ha : OnAxis A ζ s) (hb : OnAxis B ζ (7 * s)) (hs : s = 1 ∨ s = 7) :
    (∃ τ, τ ≠ 0 ∧ Shift A ζ s τ) ∨ ∃ τ, τ ≠ 0 ∧ Shift A ζ (2 * s) τ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, _, h₇, h₈⟩ := separated hs
  exact (single_side hp.2.2.1 hζ ha hs).imp
    (shift_opposite hp hζ hb h₅ h₇ h₁ h₂) (shift_opposite hp hζ hb h₆ h₈ h₃ h₄)

theorem Shift.reverse (h : Shift A ζ i τ) : Shift A ζ (-i) (-τ) := by
  rw [Shift, neg_neg, ← h, Finset.image_image]
  simp

variable {K : Type*} [Field K] {ω : K}

theorem Shift.coeff_eq (h : Shift A ζ i τ) (hω : IsPrimitiveRoot ω 29) :
    coeff A ζ ω i = χ ω τ * coeff A ζ ω (-i) := by
  rw [coeff, coeff, ← h, transform, transform,
    Finset.sum_image (add_left_injective τ).injOn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => (char_add hω x τ).trans (mul_comm _ _)

variable [CharP K 5]

theorem coeff_ne (h : SplitsIntoCycles 6 5 (completedRow A)) (hζ : IsPrimitiveRoot ζ 25)
    (ha : OnAxis A ζ s) (hi : i ∈ axis s) (hn : i ≠ 0) (hω : IsPrimitiveRoot ω 29) :
    coeff A ζ ω i ≠ 0 := by
  obtain ⟨hp, hd⟩ := axis_size h hζ ha hi
  rw [ite_eq_right hn, add_zero] at hd
  have hl : (maskAt A ζ i).card ≤ 29 := by
    simpa only [ZMod.card] using Finset.card_le_univ (maskAt A ζ i)
  exact binary_indicator_nonzero hω hd hp (by omega)

end ConductorDescent.Progression
