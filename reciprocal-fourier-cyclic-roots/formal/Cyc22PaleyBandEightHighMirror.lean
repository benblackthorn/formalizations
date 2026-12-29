module

import Cyc22SixSingleCircle
public import Cyc22PaleyBandEightHighComplex

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming chi → beam
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming wave_separates → capWave_injective

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open BandSeven.Parity

theorem pair_split (p : Panel) (hs : p.total = 0) (he : qb p = 0) :
    ∃ a b : F, a ≠ b ∧ a ≠ -b ∧
      ∀ t ∈ p.points, t = a ∨ t = -a ∨ t = b ∨ t = -b := by
  unfold Panel.total at hs
  unfold qb at he
  have hu : (p.a+p.b)*(p.a+p.c)*(p.b+p.c) = 0 := by
    linear_combination he + (p.a*p.b+p.a*p.c+p.b*p.c)*hs
  rcases mul_eq_zero.mp hu with h|h
  · rcases mul_eq_zero.mp h with h|h
    · have hb : p.b = -p.a := by linear_combination h
      have hd : p.d = -p.c := by linear_combination hs - h
      refine ⟨p.a,p.c,p.ac,by rw [← hd]; exact p.ad,?_⟩
      intro t ht
      rw [Panel.mem,hb,hd] at ht
      exact ht
    · have hc : p.c = -p.a := by linear_combination h
      have hd : p.d = -p.b := by linear_combination hs - h
      refine ⟨p.a,p.b,p.ab,by rw [← hd]; exact p.ad,?_⟩
      intro t ht
      rw [Panel.mem,hc,hd] at ht
      rcases ht with ht|ht|ht|ht
      · exact .inl ht
      · exact .inr (.inr (.inl ht))
      · exact .inr (.inl ht)
      · exact .inr (.inr (.inr ht))
  · have hc : p.c = -p.b := by linear_combination h
    have hd : p.d = -p.a := by linear_combination hs - h
    refine ⟨p.a,p.b,p.ab,by rw [← hc]; exact p.ac,?_⟩
    intro t ht
    rw [Panel.mem,hc,hd] at ht
    rcases ht with ht|ht|ht|ht
    · exact .inl ht
    · exact .inr (.inr (.inl ht))
    · exact .inr (.inr (.inr ht))
    · exact .inr (.inl ht)

theorem even_ne (q : C22ProjectiveRoot) {h a b : F} (hh : h ≠ 0)
    (ha : a ≠ b) (hb : a ≠ -b) : evenPart q h a ≠ evenPart q h b := by
  intro he
  unfold evenPart at he
  have hz : (beam q h a - beam q h b) * (beam q h a - beam q (-h) b) = 0 := by
    linear_combination beam q h a * he - beam_inv q h a + beam_inv q h b
  rcases mul_eq_zero.mp hz with e|e
  · exact ha (mul_left_cancel₀ hh (capWave_injective q (sub_eq_zero.mp e)))
  · have hu : h*a = -h*b := capWave_injective q (sub_eq_zero.mp e)
    exact hb (mul_left_cancel₀ hh (hu.trans (by ring : -h*b = h*(-b))))

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
