module

public import Cyc22PaleyBandSixUpperFive
public import Cyc22PaleyBandSixUpperPivotFive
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

theorem five_lift (u : IntegralDual M) (v : IntegralDual L)
    (hm : M.card = 5) (hl : L.card = 1) (hp : 3 ≤ P.card) (hn : 2 ≤ N.card)
    (hd : Disjoint P N) (g : ChannelsAt q M L P N A B) :
    ∃ a b c d e h, FiveJet u v P N a b c d e h := by
  obtain ⟨p⟩ := choose_window hp hn
  obtain ⟨f,w,hf,lift⟩ := Table.lift_rows (five_solitary u v p hm hd)
    (five_depend u v hm hl g) parameter_divisible
  refine ⟨(adjust u 0 4 (w 0)),(adjust u 1 4 (w 1)),(adjust u 2 4 (w 2)),
    (adjust u 3 4 (w 3)),(adjust u 4 4 (w 4)),(adjust v 0 4 f),?_⟩
  refine ⟨zero_grade v hf,?_,?_⟩
  · intro x hx
    have hr := lift (.inl ⟨x,hx⟩)
    rw [Fin.sum_univ_five] at hr
    change Ten (f * atInt parameter (row v 0 x) +
      (atInt parameter (row u 0 x) * (w 0) + atInt parameter (row u 1 x) * (w 1) +
       atInt parameter (row u 2 x) * (w 2) + atInt parameter (row u 3 x) * (w 3) +
       atInt parameter (row u 4 x) * (w 4))) at hr
    rw [adjust_row u (r := 0) (height := 4) (by decide) (by decide),
      adjust_row u (r := 1) (height := 4) (by decide) (by decide),
      adjust_row u (r := 2) (height := 4) (by decide) (by decide),
      adjust_row u (r := 3) (height := 4) (by decide) (by decide),
      adjust_row u (r := 4) (height := 4) (by decide) (by decide),
      adjust_row v (r := 0) (height := 4) (by decide) (by decide)]
    have e : Ten (unitFactor^4 * (f * atInt parameter (row v 0 x) +
      (atInt parameter (row u 0 x) * (w 0) + atInt parameter (row u 1 x) * (w 1) +
       atInt parameter (row u 2 x) * (w 2) + atInt parameter (row u 3 x) * (w 3) +
       atInt parameter (row u 4 x) * (w 4)))) :=
      dvd_mul_of_dvd_right hr _
    refine transport e ?_
    ring
  · intro x hx
    have hr := lift (.inr ⟨x,hx⟩)
    rw [Fin.sum_univ_five] at hr
    change Ten (f * atInt parameter (-(row v 0 x)) +
      (atInt parameter (row u 0 x) * (w 0) + atInt parameter (row u 1 x) * (w 1) +
       atInt parameter (row u 2 x) * (w 2) + atInt parameter (row u 3 x) * (w 3) +
       atInt parameter (row u 4 x) * (w 4))) at hr
    rw [adjust_row u (r := 0) (height := 4) (by decide) (by decide),
      adjust_row u (r := 1) (height := 4) (by decide) (by decide),
      adjust_row u (r := 2) (height := 4) (by decide) (by decide),
      adjust_row u (r := 3) (height := 4) (by decide) (by decide),
      adjust_row u (r := 4) (height := 4) (by decide) (by decide),
      adjust_row v (r := 0) (height := 4) (by decide) (by decide)]
    have e : Ten (unitFactor^4 * (f * atInt parameter (-(row v 0 x)) +
      (atInt parameter (row u 0 x) * (w 0) + atInt parameter (row u 1 x) * (w 1) +
       atInt parameter (row u 2 x) * (w 2) + atInt parameter (row u 3 x) * (w 3) +
       atInt parameter (row u 4 x) * (w 4)))) :=
      dvd_mul_of_dvd_right hr _
    refine transport e ?_
    rw [map_neg]
    ring

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
