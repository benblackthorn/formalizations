module

public import ConductorDescent.Applications.AxisMoves
import ConductorDescent.Applications.AxisEquations
import ConductorDescent.Applications.InnerSquare
import ConductorDescent.Applications.MixedCharacters
import ConductorDescent.Applications.OrbitNonsquare
import ConductorDescent.Applications.OuterRatio

/-!
# Constraints on the outer translations

A nonsquare excludes the inner translation on either row.
Having found the two outer translations, choose a new character
for the first row. The exceptional ratio is now forced and the
mixed equation determines the relative displacement.
-/

public section

namespace ConductorDescent.Progression

variable {A B : CyclicTime 29 → ℂ} {ζ : ℂ} {s : Fin 25}
  {K : Type*} [Field K] [CharP K 5] {ω : K} {τ σ : ZMod 29}

theorem outer_shift (hp : SplitPair 6 A B) (hζ : IsPrimitiveRoot ζ 25)
    (ha : OnAxis A ζ s) (hb : OnAxis B ζ (7 * s)) (hs : s = 1 ∨ s = 7)
    (hω : IsPrimitiveRoot ω 29) : ∃ τ, τ ≠ 0 ∧ Shift A ζ (2 * s) τ := by
  rcases shifts hp hζ ha hb hs with ⟨t, ht, he⟩ | he
  · obtain ⟨ξ, hξ, hn⟩ := inner_nonsquare hω ht
    have hf := internal_steps hp hζ ha hb hs hξ
    have hu : -s ≠ 0 := neg_ne_zero.mpr (separated hs).2.2.2.2.1
    have hv := coeff_ne hp.2.2.1 hζ ha (show -s ∈ axis s by simp [axis]) hu hξ
    dsimp only at hf
    rw [he.coeff_eq hξ] at hf
    exfalso
    exact hn (inner_square (char_primitive hξ ht) (stable_transform hξ _)
      (stable_transform hξ _) (stable_transform hξ _) hv hf)
  exact he

theorem relative_shift (hp : SplitPair 6 A B) (hζ : IsPrimitiveRoot ζ 25)
    (ha : OnAxis A ζ s) (hb : OnAxis B ζ (7 * s)) (hs : s = 1 ∨ s = 7)
    (hω : IsPrimitiveRoot ω 29) (ht : τ ≠ 0) (hu : σ ≠ 0)
    (hx : Shift A ζ (2 * s) τ) (hy : Shift B ζ (2 * (7 * s)) σ) :
    4 * σ = 3 * τ := by
  obtain ⟨ξ, hξ, hn⟩ := outer_nonsquare hω ht
  have hf := internal_steps hp hζ ha hb hs hξ
  have hm := mixed_step hp hζ ha hb hs hξ
  have hu' : -s ≠ 0 := neg_ne_zero.mpr (separated hs).2.2.2.2.1
  have hv := coeff_ne hp.2.2.1 hζ ha (show -s ∈ axis s by simp [axis]) hu' hξ
  have hd : 2 * (7 * s) ≠ 0 := by rcases hs with rfl | rfl <;> decide
  have ha' := coeff_ne hp.2.2.2.1 hζ hb
    (show -(2 * (7 * s)) ∈ axis (7 * s) by simp [axis]) (neg_ne_zero.mpr hd) hξ
  have he' := coeff_ne hp.2.2.2.1 hζ hb
    (show 2 * (7 * s) ∈ axis (7 * s) by simp [axis]) hd hξ
  dsimp only at hf hm
  rw [hx.coeff_eq hξ] at hm hf
  refine shift_equation hξ (fourth_ne ha' he') hm ?_ ?_
  · exact outer_ratio (char_primitive hξ ht) (stable_transform hξ _) (stable_transform hξ _)
      (stable_transform hξ _) hv hf hn
  rw [hy.coeff_eq hξ]
  exact fourth_ratio (char_primitive hξ hu) (stable_transform hξ _)

end ConductorDescent.Progression
