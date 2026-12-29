module

import Cyc22RestNonsquare
public import Cyc22PaleyBandEightTieCenterRead

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming tenth_power → power_ten

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open BandSeven.Parity

variable {p : Panel}

theorem cross_bounds (hz : 0 ∉ p.points) (h₂ : qa p = p.total^2)
    {A B D : F} (ha : A = -qb p - p.total^3) (hb : B = -qc p - p.total*qb p)
    (hd : D = -p.total*qc p) :
    2*A*B+p.total*A^2 = 0 ∧ B^2+2*A*D-p.total^2*A^2 = 0 := by
  apply quartic_comparison (D := 2*B*D-qb p*A^2) (E := D^2-1-qc p*A^2) p
  intro t ht
  have hu := quartic p ht
  rw [h₂] at hu
  have he : t^5 = A*t^2+B*t+D := by
    rw [ha,hb,hd]
    linear_combination (t+p.total)*hu
  have hs : (A*t^2+B*t+D)^2 = 1 := by
    rw [← he,← pow_mul]
    exact power_ten (fun h => hz (h ▸ ht))
  linear_combination hs - A^2*hu

theorem cross_alternative (hz : 0 ∉ p.points) (hs : p.total ≠ 0)
    (h₂ : qa p = p.total^2) :
    qb p = -(p.total^3) ∨ (qb p = p.total^3 ∧ qc p = -2*p.total^4) := by
  by_cases h₃ : qb p = -(p.total^3)
  · exact .inl h₃
  right
  let A := -qb p-p.total^3
  let B := -qc p-p.total*qb p
  let D := -p.total*qc p
  have hn : A ≠ 0 := by
    intro he
    apply h₃
    dsimp only [A] at he
    linear_combination -he
  obtain ⟨hu,hv⟩ := cross_bounds (A := A) (B := B) (D := D) hz h₂ rfl rfl rfl
  have hm : 2*B+p.total*A = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination hu
  have hl : 8*D-3*p.total^2*A = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination 4*hv - (2*B-p.total*A)*hm
  dsimp only [A,B,D] at hm hl
  have hr : qb p = p.total^3 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (15:F) ≠ 0 by decide) (pow_ne_zero 2 hs))
    have char11 : (11 : F) = 0 := by decide
    linear_combination hl - 4*p.total*hm - 2*p.total^5*char11
  refine ⟨hr,?_⟩
  apply mul_left_cancel₀ (show (2:F) ≠ 0 by decide)
  linear_combination -hm - 3*p.total*hr

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
