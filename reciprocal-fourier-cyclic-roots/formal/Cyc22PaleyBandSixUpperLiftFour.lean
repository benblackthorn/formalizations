module

public import Cyc22PaleyBandSixUpperFour
public import Cyc22PaleyBandSixUpperPivotFour
public import Cyc22PaleyBandSixUpperJet
import Mathlib.Algebra.BigOperators.Fin

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

variable {M L P N : Keys} {q : C22ProjectiveRoot} {A B : Signal}

theorem four_lift (u : IntegralDual M) (v : IntegralDual L)
    (hm : M.card = 4) (hl : L.card = 2) (hp : 3 ≤ P.card) (hn : 2 ≤ N.card)
    (g : ChannelsAt q M L P N A B) :
    ∃ a b c h d e, FourJet u v P N a b c h d e := by
  obtain ⟨p⟩ := choose_window hp hn
  obtain ⟨f,w,hf,lift⟩ := Table.lift_rows (four_solitary u v p hm hl)
    (four_depend u v hm hl g) parameter_divisible
  refine ⟨(adjust u 0 3 (w 0)),(adjust u 1 3 (w 1)),(adjust u 2 3 (w 2)),
    (adjust u 3 3 f),(adjust v 0 3 (w 3)),(adjust v 1 3 (w 4)),?_⟩
  refine ⟨adjust_unit u (by decide) hf,?_,?_⟩
  · intro x hx
    have hr := lift (.inl ⟨x,hx⟩)
    rw [Fin.sum_univ_five] at hr
    change Ten (f * atInt parameter (row u 3 x) +
      (atInt parameter (row u 0 x) * (w 0) + atInt parameter (row u 1 x) * (w 1) +
       atInt parameter (row u 2 x) * (w 2) + atInt parameter (row v 0 x) * (w 3) +
       atInt parameter (row v 1 x) * (w 4))) at hr
    rw [adjust_row u (r := 0) (height := 3) (by decide) (by decide),
      adjust_row u (r := 1) (height := 3) (by decide) (by decide),
      adjust_row u (r := 2) (height := 3) (by decide) (by decide),
      adjust_row u (r := 3) (height := 3) (by decide) (by decide),
      adjust_row v (r := 0) (height := 3) (by decide) (by decide),
      adjust_row v (r := 1) (height := 3) (by decide) (by decide)]
    have e : Ten (unitFactor^3 * (f * atInt parameter (row u 3 x) +
      (atInt parameter (row u 0 x) * (w 0) + atInt parameter (row u 1 x) * (w 1) +
       atInt parameter (row u 2 x) * (w 2) + atInt parameter (row v 0 x) * (w 3) +
       atInt parameter (row v 1 x) * (w 4)))) :=
      dvd_mul_of_dvd_right hr _
    refine transport e ?_
    ring
  · intro x hx
    have hr := lift (.inr ⟨x,hx⟩)
    rw [Fin.sum_univ_five] at hr
    change Ten (f * atInt parameter (row u 3 x) +
      (atInt parameter (row u 0 x) * (w 0) + atInt parameter (row u 1 x) * (w 1) +
       atInt parameter (row u 2 x) * (w 2) + atInt parameter (-(row v 0 x)) * (w 3) +
       atInt parameter (-(row v 1 x)) * (w 4))) at hr
    rw [adjust_row u (r := 0) (height := 3) (by decide) (by decide),
      adjust_row u (r := 1) (height := 3) (by decide) (by decide),
      adjust_row u (r := 2) (height := 3) (by decide) (by decide),
      adjust_row u (r := 3) (height := 3) (by decide) (by decide),
      adjust_row v (r := 0) (height := 3) (by decide) (by decide),
      adjust_row v (r := 1) (height := 3) (by decide) (by decide)]
    have e : Ten (unitFactor^3 * (f * atInt parameter (row u 3 x) +
      (atInt parameter (row u 0 x) * (w 0) + atInt parameter (row u 1 x) * (w 1) +
       atInt parameter (row u 2 x) * (w 2) + atInt parameter (-(row v 0 x)) * (w 3) +
       atInt parameter (-(row v 1 x)) * (w 4)))) :=
      dvd_mul_of_dvd_right hr _
    refine transport e ?_
    rw [map_neg,map_neg]
    ring

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
