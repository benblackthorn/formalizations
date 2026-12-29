module

public import Cyc22IntegralSecond
public import Cyc22IntegralLate

/-! Lower-order terms needed for the degree-eight and degree-nine reductions. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter.Upper

variable {p : Masks} {Q : Quad} {f g : Digits} {c : F} {j : Jet}

/-- Normalized leading values and specified vanishing and second-order digit relations. -/
structure Clean (f g : Digits) : Prop where
  monic : f 0 4 = 1
  middle : f 0 2 = 6
  vanishFifth : f 1 5 = 0
  vanishThird : f 1 3 = 0
  vanishSecond : g 1 2 = 0
  vanishZero : g 1 0 = 0
  fixedLinear : g 2 1 = 0
  secondFour : f 2 4 = 6 * f 2 6

theorem Dossier.clean (h : Dossier p Q j c f g) : Clean f g := by
  have hf := h.aligned.record.frames
  have e := h.early
  have l := h.centered_leading
  have hp : f 0 2 = 6 := by rw [l.p]; decide
  have ha : f 0 0 = -1 := by rw [l.a]; decide
  have hg : g 0 0 = 0 := by rw [l.constant, mul_zero, neg_zero]
  have h5 : f 1 5 = 0 := by
    apply mul_left_cancel₀ (show (720 : F) ≠ 0 by decide)
    linear_combination large_first h.large
  have h2 : g 1 2 = 0 := by rw [← e.firstTop, h5, zero_mul]
  have h0 : g 1 0 = 0 := by
    have he := e.firstZero
    rw [hg, ha] at he
    linear_combination he
  have h1 := hf.flat h.slope_live 2 (by decide) (by decide)
  refine ⟨hf.top, hp, h5, ?_, h2, h0, h1, ?_⟩
  · have he := e.firstThree
    rw [hg, h0, l.h, h2] at he
    apply mul_right_cancel₀ h.slope_live
    linear_combination he
  · have he := e.secondFour
    rw [hg, h1, l.h, hp, ← e.secondTop] at he
    apply mul_right_cancel₀ h.slope_live
    linear_combination he

theorem Dossier.late (h : Dossier p Q j c f g) : Late f g := by
  have e := h.aligned.omitted
  rw [(column_values h.lower).1] at e
  exact IntegralJet.late h.aligned.record.frames h.aligned.tracks.site_injective e
    h.centered_leading

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
