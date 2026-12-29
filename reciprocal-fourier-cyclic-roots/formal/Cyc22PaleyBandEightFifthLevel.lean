module

public import Cyc22SevenGauss
public import Cyc22PaleyBandEightFifthNonzero

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open BandSeven.Parity

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne (fifth_sign)

private theorem repeat_value (a b c : F)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    a = b ∨ a = c ∨ b = c := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> simp

theorem constant_term {p : Panel} (hz : 0 ∉ p.points)
    (h₂ : qa p = p.total^2) (h₃ : qb p = -(p.total^3)) :
    qc p = p.total^4 := by
  have hv (x : F) (hx : x ∈ p.points) :
      x^5 = (p.total^4-qc p)*x - p.total*qc p := by
    have hr := quartic p hx
    rw [h₂,h₃] at hr
    linear_combination (x+p.total)*hr
  have he (x y : F) (hx : x ∈ p.points) (hy : y ∈ p.points)
      (hxy : x ≠ y) (ht : x^5 = y^5) : qc p = p.total^4 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination hv x hx - hv y hy - ht
  have ha : p.a ∈ p.points := (p.mem _).mpr (.inl rfl)
  have hb : p.b ∈ p.points := (p.mem _).mpr (.inr (.inl rfl))
  have hc : p.c ∈ p.points := (p.mem _).mpr (.inr (.inr (.inl rfl)))
  have hn (x : F) (hx : x ∈ p.points) : x ≠ 0 := fun h => hz (h ▸ hx)
  rcases repeat_value _ _ _ (fifth_sign _ (hn _ ha)) (fifth_sign _ (hn _ hb))
      (fifth_sign _ (hn _ hc)) with h|h|h
  · exact he _ _ ha hb p.ab h
  · exact he _ _ ha hc p.ac h
  · exact he _ _ hb hc p.bc h

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
