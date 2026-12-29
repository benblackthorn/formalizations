module

public import BHP9CrossedTrace
public import BHT1LetterRanks
public import BHC5BalanceTensor

public section

/- A physical instance at the original unit 1.  There is no separate
   assumption identifying a letter with a freely supplied 36-slot array. -/
namespace BHP9.Packing.AutomaticMinus

open Butson.TensorScale.Literal.Bridge (letters)
open Butson.SheetMeasure.Physical (Balanced)
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem first_crossed (H : Matrix I I ℂ) (six : Fintype.card I = 6) :
    Crossed H (letters 12 H 1) := by
  intro i j k l
  let n := ((1 : (ZMod 12)ˣ) : ZMod 12).val
  have hn : n = 1 := (by decide : ((1 : (ZMod 12)ˣ) : ZMod 12).val = 1)
  have hc : (Fintype.card I : ℂ) = 6 := by rw [six]; norm_num
  change 6 * ((Fintype.card I : ℂ)⁻¹ *
    (H i l ^ n * conj (H k l ^ n) * H k j ^ n * conj (H i j ^ n))) = _
  rw [hc, ← mul_assoc, mul_inv_cancel₀ (show (6:ℂ) ≠ 0 by norm_num), one_mul]
  simp only [hn, pow_one]

theorem first_hit (H : Matrix I I ℂ) (six : Fintype.card I = 6)
    (hb : Balanced H) (t : ℝ) (ht : t ≠ 2)
    (tr : ((letters 12 H 1)^4).trace = 30 + 3 * (t : ℂ))
    (bound : (∑ i : I, ∑ k : I,
      Complex.normSq (∑ j : I, (H i j * conj (H k j))^2)) ≤ 816) :
    ∃ i j : I × I, MinusGate.test (letters 12 H 1) t i j ≠ 0 := by
  refine crossed_hit H (letters 12 H 1) t six (first_crossed H six) hb.flat
    ?_ ?_ ht tr bound
  · intro i k ne
    simpa only [ite_eq_right ne] using hb.rows i k
  · intro j l ne
    simpa only [ite_eq_right ne] using hb.cols j l

end BHP9.Packing.AutomaticMinus
