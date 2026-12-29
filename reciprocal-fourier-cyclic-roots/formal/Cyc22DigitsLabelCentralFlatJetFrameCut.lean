module

public import Cyc22DigitsLabelCentralFlatJetCompare

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- A closed scalar proposition on the actual negative set.
Only a zero leading coefficient reaches the higher test. -/
abbrev ScalarAllowed (N : Keys) : Prop :=
  (sixOf N).w = 0 →
    N = {3,4,5,9} ∨ N = {3,7,8,9} ∨ N = delayed ∨ RegularPass N (sixOf N)

/-- Clean triples normalized to first mean zero and second mean zero or one. -/
structure Trimmed (y t : Labels) : Prop where
  hy : Clean y
  ht : Clean t
  centred : mean y = 0
  chart : (mean t = 0 ∧ (y = straight 1 ∨ y = skewBase)) ∨ mean t = 1

variable {N : Keys} {y t : Labels}

theorem regular_forbidden (q : C22ProjectiveRoot) (f : Trimmed y t)
    (h : RegularPass N (sixOf N)) (hz : signedBorder N y t 0 1 = 0) : False := by
  have hj := jets_of_border f.hy f.ht f.centred hz
  have hm : mean t = 0 := (mul_eq_zero.mp hj.drift).resolve_right h.1
  obtain ⟨hq,hu⟩ := centred_read hj hm
  obtain ⟨hp,hs⟩ := slope_ratio f.hy f.ht h hj.lead hq
  have hh := slope_square f.hy f.ht hp hs hu
  obtain ⟨hr,hb⟩ := hp.2 hh
  have he : y = straight 1 ∨ y = skewBase :=
    (f.chart.resolve_right (fun h' => zero_ne_one (hm.symm.trans h'))).2
  rcases he with rfl|rfl
  · exact straight_forbidden q f.ht hm hr hh hs hz
  have hk : cub skewBase ≠ 0 := by decide
  exact skew_forbidden q hm (hb (nonprogression_gate f.hy f.ht hs hu hh hk)) hs hu hz

theorem frame_cut (q : C22ProjectiveRoot) (f : Trimmed y t)
    (h : ScalarAllowed N) (hz : signedBorder N y t 0 1 = 0) :
    N = cutSet 0 1 ∨ N = cutSet 1 0 := by
  have hd : mean t = 0 ∨ mean t = 1 := f.chart.imp And.left id
  rcases h (jets_of_border f.hy f.ht f.centred hz).lead with h₁|h₂|h₃|h₄
  · exact Or.inl (h₁.trans cut_controls.1.symm)
  · exact Or.inr (h₂.trans cut_controls.2.symm)
  · subst N
    exact False.elim (delay_contradiction q f.hy f.ht f.centred hd hz)
  exact False.elim (regular_forbidden q f h₄ hz)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
