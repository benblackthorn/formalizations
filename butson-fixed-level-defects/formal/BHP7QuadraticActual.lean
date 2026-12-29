module

public import BHP7QuadraticStatement
public import BHP3DisplayStatement
public import BHP7SignGram
public import BHP7Six
public import BHP7LiteralRoot

import BHP7FirstFactor

public section

noncomputable section

namespace BHP7Quadratic
open Butson.EightGap Butson.EightGap.Spin

variable {m : ℕ}

theorem six_read :
    six = Digits.input Digits.Six.table Digits.Six.literalRoot := rfl

theorem signs (K : Matrix (Fin m) (Fin m) ℝ) :
    realHadamard K ↔ RealHadamard K := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s,by simpa only [Fintype.card_fin] using h⟩
  · intro h
    exact ⟨h.sign,by simpa only [Fintype.card_fin] using h.rows⟩

theorem actual_BH (K : Matrix (Fin m) (Fin m) ℝ) (hk : realHadamard K) :
    BHP3Printed.BH (product K) 8 := by
  have k := (signs K).mp hk
  have s : Core six := by
    rw [six_read]
    exact Digits.Six.physical Digits.Six.literalRoot_primitive
  have h := ordered_balanced k s.balanced
  change BHP3Printed.BH (ordered K six) 8
  exact ⟨h.flat, h.rows, ordered_upper k s.eighth⟩

end BHP7Quadratic
