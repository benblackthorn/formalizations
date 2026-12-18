module

public import ConductorDescent.Applications.DigitBin
import ConductorDescent.Applications.ChainSupport

/-!
# Excluding the reflected double at length twenty-nine

The fourth difference on the first row consists of the two
ordered pairs (5,1) and (1,22). The second row supplies none.
Label 1 has no other occurrence up to sign outside that block,
yet the row already has five different labels.
-/

public section

namespace ConductorDescent

private def first : Finset (Fin 25) := {0, 1, 5, 6, 22}

private def second : Finset (Fin 25) := {0, 3, 11, 14, 19, 20}

private theorem first_bin :
    ((first ×ˢ first).filter fun p => p.1 - p.2 = 4) = {(5, 1), (1, 22)} := by decide

private theorem second_bin :
    ((second ×ˢ second).filter fun p => p.1 - p.2 = 4) = ∅ := by decide

/-- Exclusion of the third marked class by supports alone.
The common power can be any multiple of five. -/
theorem no_reflected_double {a L : ℕ} {A B : CyclicTime 29 → ℂ}
    (hp : (A, B) ∈ normalizedPairs (5 ^ (a + 1)) (CyclicTime 29))
    (hl : 5 ∣ L) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 25)
    (ha : rowLabels L A = ({0, 1, 5, 6, 22} : Finset (Fin 25)).image (SharpData.phase ζ))
    (hb : rowLabels L B =
      ({0, 3, 11, 14, 19, 20} : Finset (Fin 25)).image (SharpData.phase ζ)) : False := by
  let f := SharpData.phase ζ
  change rowLabels L A = first.image (SharpData.phase ζ) at ha
  change rowLabels L B = second.image (SharpData.phase ζ) at hb
  have h₁ : blockBin A L (f 4) = {(f 5, f 1), (f 1, f 22)} := by
    rw [SharpData.digit_bin hζ ha, first_bin, Finset.image_insert, Finset.image_singleton]
  have h₂ : blockBin B L (f 4) = ∅ := by
    rw [SharpData.digit_bin hζ hb, second_bin, Finset.image_empty]
  have h : Unpaired A B L (f 1) := by
    refine ⟨SharpData.phase_nonzero hζ (by decide), ?_,
      SharpData.missing_digit hζ hb (by decide), ?_⟩
    · unfold f
      rw [← SharpData.phase_neg hζ]
      exact SharpData.missing_digit hζ ha (by decide)
    unfold f
    rw [← SharpData.phase_neg hζ]
    exact SharpData.missing_digit hζ hb (by decide)
  have he := unpaired_chain_support hp hl
    (SharpData.phase_nonzero hζ (i := 4) (by decide)) h₁ h₂ h
  rw [ha, Finset.card_image_of_injective _ (SharpData.phase_injective hζ)] at he
  exact (by decide : ¬ first.card ≤ 4) he

end ConductorDescent
