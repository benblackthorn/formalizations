module

public import BHT11LevelsStatement
public import BHT11FifthNamed
import BHT11PrescribedDirect

public section

namespace BHT11Prescribed.Witness

open BHT11Amplify (full)
open BHT11FifthGap (Axis board marked)
open BHT11FifthGap.Explicit (model full_named)

/-- The level criterion and the first external clock use the two distinct clauses.
    The marked seed and the clocked product both use the literal model. -/
theorem first_clock :
    ¬ BHT11Levels.equalAt 5 ∧
    (marked Complex.ofRealHom model, marked (Rat.castHom ℂ) model) = (64, 40) ∧
    Fintype.card (Axis 1) = 125 ∧
    625 * full Complex.ofRealHom (board model 1) =
      625 * full (Rat.castHom ℂ) (board model 1) + 24 * 125^2 := by
  have h := BHT11Prescribed.Direct.realization
  have outside : ¬ BHT11Levels.exceptional 5 := by
    unfold BHT11Levels.exceptional
    decide
  have size : Fintype.card (Axis 1) = 125 := (full_named 1).1.trans (by decide)
  refine ⟨fun e => outside ((h.1 5).1.mp e), h.2.2.2.2.1, size, ?_⟩
  have gap := h.2.2.2.2.2 1
  rw [size] at gap
  exact gap

/-- A seed from the printed existential, with its first clock at the same seed. -/
theorem supplied_first_clock :
    ∃ H : Matrix BHT11FifthGap.Base BHT11FifthGap.Base ℂ,
      Fintype.card BHT11FifthGap.Base = 25 ∧ (∀ i j, H i j ^ 5 = 1) ∧
      BHT11Amplify.hadamard H ∧
      (marked Complex.ofRealHom H, marked (Rat.castHom ℂ) H) = (64, 40) ∧
      Fintype.card (Axis 1) = 125 ∧
      625 * full Complex.ofRealHom (board H 1) =
        625 * full (Rat.castHom ℂ) (board H 1) + 24 * 125^2 := by
  obtain ⟨H, base, fifth, gram, mark, clocks⟩ := BHT11Prescribed.Direct.answer.2
  have size : Fintype.card (Axis 1) = 125 := (full_named 1).1.trans (by decide)
  have gap := clocks 1
  rw [size] at gap
  exact ⟨H, base, fifth, gram, mark, size, gap⟩

end BHT11Prescribed.Witness
