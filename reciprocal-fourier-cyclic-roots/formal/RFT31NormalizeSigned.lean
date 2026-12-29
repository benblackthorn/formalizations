module

public import RFT31P17Statement
public import RFT31NormalizeStatement
import RFT31P17Literal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Dephase

open NinthRoster NinthRoster.CyclicFibre AnchorSlot

theorem signedDigits (b : Bool) (j : Time) :
    tone (word 16 b) j.val = P17.color b j ∧
    height (word 16 b) j = P17.height b j := by
  refine P17.time_cases (P := fun k =>
    tone (word 16 b) k.val = P17.color b k ∧
    height (word 16 b) k = P17.height b k) ?_ j
  intro i
  cases b <;> fin_cases i <;> decide

theorem oppositeDigits (j : Time) :
    tone (word 16 false) j.val = tone (word 16 true) j.val ∧
    height (word 16 false) j = -height (word 16 true) j := by
  rw [(signedDigits false j).1, (signedDigits true j).1,
    (signedDigits false j).2, (signedDigits true j).2]
  rw [P17.color_pair, P17.color_pair, P17.height_pair, P17.height_pair]
  cases P17.raised j <;> simp

theorem originalP17 (b : Bool) (u t : ℂ) : member 16 b u t = P17.letter b u t := by
  funext j
  change u ^ tone (word 16 b) j.val * t ^ height (word 16 b) j =
    u ^ P17.color b j * t ^ P17.height b j
  rw [(signedDigits b j).1, (signedDigits b j).2]

theorem role17 : oppositeRole :=
  ⟨oppositeDigits, by decide, originalP17⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Dephase
