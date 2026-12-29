module

public import RFT31NinthTransport
import RFT31CyclicCover
import RFT31NineParameters

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre

open RigidTrace

variable {ξ ω : ℂ} {x y : Pair}

theorem three_unit : IsUnit (3 : Time) := (invertible_iff _).mpr (by decide)

theorem four_unit : IsUnit (4 : Phase) := (invertible_iff _).mpr (by decide)

theorem triple_word (b : Bool) (j : Time) : rigid b (3 * j) = 4 * rigid b j := by
  refine P17.time_cases (P := fun i => rigid b (3 * i) = 4 * rigid b i) ?_ j
  intro i
  cases b <;> fin_cases i <;> rfl

theorem triple_period (b : Bool) (hξ : IsPrimitiveRoot ξ 9) (h : Time) :
    autocorrelation (rigid b) ξ (3 * h) =
      autocorrelation (rigid b) (ξ ^ (4 : Phase).val) h := by
  symm
  refine Fintype.sum_equiv (scale 3 three_unit) _ _ ?_
  intro j
  change (ξ ^ (4 : Phase).val) ^ (rigid b (j + h) - rigid b j).val =
    ξ ^ (rigid b (3 * j + 3 * h) - rigid b (3 * j)).val
  rw [← mul_add, triple_word, triple_word, ← mul_sub, rescale hξ.pow_eq_one]

theorem negative_period (w : Word) (hξ : IsPrimitiveRoot ξ 9) (h : Time) :
    autocorrelation w ξ (-h) = autocorrelation w (ξ ^ (-1 : Phase).val) h := by
  symm
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ ?_
  intro j
  change (ξ ^ (-1 : Phase).val) ^ (w (j + h) - w j).val =
    ξ ^ (w (j + h + -h) - w (j + h)).val
  rw [← rescale hξ.pow_eq_one, neg_one_mul, neg_sub, add_neg_cancel_right]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre
