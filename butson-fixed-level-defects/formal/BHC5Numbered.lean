module

public import BHC5ActualHaar
public import BHC5TowerLevel
public import BHT4TowerLevel
public import BHP3OrderedDefects

public section

/-! Corollary 5. All phases are indexed by their actual row and column
labels. Share c g X Y b means r^(((g:ℝ)−c)/2) * (Y r / X r) → b.
The exponent is not a quotient of naturals. -/

noncomputable section
open Filter BHP3Rect BHT4Block.Physical
namespace Butson.SheetMeasure.FifthInflation
open BHT4Block.Physical renaming dimension → size

open LocalVolume.Hilbert

/-- Rational-share limit with an eventually positive real denominator. -/
@[expose] def rate (c g : ℕ) (b : ℝ) (X Y : ℕ → ℝ) : Prop :=
  (∀ᶠ r in atTop, 0 < X r) ∧ Share c g X Y b

/-- Full and dephased rates with a common coefficient for all choices of anchor. -/
@[expose] def both {I : ℕ → Type} [∀ r, Fintype (I r)] (c g : ℕ) (b : ℝ)
    (M : ∀ r, Matrix (I r) (I r) ℂ) : Prop :=
  rate c g b
      (fun r => (Module.finrank ℝ (Numbered.rows Complex.ofRealHom (M r)) : ℝ))
      (fun r => (Module.finrank ℚ (Numbered.rows (Rat.castHom ℂ) (M r)) : ℝ)) ∧
  ∀ a : ∀ r, I r, rate c g b
      (fun r => ((Numbered.defects (M r) (a r)).1 : ℝ))
      (fun r => ((Numbered.defects (M r) (a r)).2 : ℝ))

/-- At levels divisible by five, one divisor works for every primitive Fourier root. -/
@[expose] def multiplesOfFive : Prop :=
  ∀ (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5),
    let c := size (C ζ hζ)
    let g := size (G ζ hζ)
    ∃ bH : ℝ, 0 < bH ∧
      both (I := BHT4Block.Tower.Word) c g bH (BHT4Block.Tower.matrix ζ hζ) ∧
      ∀ (q : ℕ) [NeZero q], 5 ∣ q →
        ∃ m : ℕ, 0 < m ∧ m ∣ q ∧
          ∀ (ξ : ℂ), IsPrimitiveRoot ξ q →
            let M := fun r => Physical.tower q r (Integral.powers ζ hζ.pow_eq_one) ξ
            (∀ r : ℕ, 0 < r → IsLeast (Level.attainable (M r)) q) ∧
            both (I := Physical.Word q) c g (bH / (m : ℝ)) M

end Butson.SheetMeasure.FifthInflation
end
