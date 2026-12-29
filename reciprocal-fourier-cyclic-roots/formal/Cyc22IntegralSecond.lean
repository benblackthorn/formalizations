module

public import Cyc22IntegralDossier
public import Cyc22IntegralThreeDrops
public import Cyc22IntegralSixDrops

/-! Second order at the same eight sites forces both the double and the displaced midpoint. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter.Upper

variable {p : Masks} {Q : Quad} {f g : Digits} {c : F} {j : Jet}

/-- Second-order relations between six-site coefficients and the jet parameters. -/
structure SecondOrder (j : Jet) (f : Digits) : Prop where
  sixTop : 42 * f 2 6 = -j.u
  sixNext : 30 * f 2 5 = -j.t * j.u
  threeTop : 12 * f 2 6 = -j.E
  threeNext : 6 * (f 2 5 - j.t * f 2 6 - j.r * f 2 6) = j.r * j.E

theorem Dossier.early (h : Dossier p Q j c f g) : Early f g :=
  IntegralJet.early h.aligned.record.frames h.aligned.tracks.site_injective

theorem Dossier.slope_live (h : Dossier p Q j c f g) : g 0 1 ≠ 0 := by
  rw [h.leading.slope]
  exact h.leading.live

theorem Dossier.second (h : Dossier p Q j c f g) : SecondOrder j f := by
  have e := h.early
  have h0 : g 0 0 = -(g 0 1 * j.r) := by rw [h.leading.slope, h.leading.constant]
  have h2 : (f 2 5 - j.t * f 2 6 - j.r * f 2 6) * g 0 1 = g 2 2 := by
    have he := e.secondFive
    rw [h0, h.leading.h, ← e.secondTop] at he
    linear_combination he
  constructor
  · have he := f26 h.large
    rw [h.aligned.record.frames.top] at he
    apply mul_left_cancel₀ (show (120 : F) ≠ 0 by decide)
    linear_combination he
  · have he := f25 h.large
    rw [h.leading.h] at he
    apply mul_left_cancel₀ (show (24 : F) ≠ 0 by decide)
    linear_combination he
  · have he := g23 h.small
    rw [← e.secondTop] at he
    apply mul_left_cancel₀ (show (2 : F) ≠ 0 by decide)
    apply mul_right_cancel₀ h.slope_live
    linear_combination he
  · have he := g22 h.small
    rw [h0, ← h2] at he
    apply mul_right_cancel₀ h.slope_live
    linear_combination he

theorem Dossier.lower (h : Dossier p Q j c f g) : Lower j := by
  have a := h.chart
  have e := h.second
  refine ⟨a.fifth, a.avoided, a.centered, a.active, ?_, ?_, a.phase, a.sign⟩
  · linear_combination 12 * e.sixTop - 42 * e.threeTop
  · linear_combination 12 * e.sixNext - 60 * e.threeNext -
      30 * (j.r + j.t) * e.threeTop

theorem Dossier.centered_leading (h : Dossier p Q j c f g) :
    Leading Q 0 0 c f g := by
  obtain ⟨ht, hr, _, _⟩ := column_values h.lower
  have e := h.leading
  rwa [ht, hr] at e

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
