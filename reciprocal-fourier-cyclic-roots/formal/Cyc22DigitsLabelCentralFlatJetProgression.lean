module

import Cyc22SixSingleCircle
public import Cyc22DigitsLabelCentralFlatJetSteady

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming wave_separates → wave_inj

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) (y : Labels) (v : F)

theorem travel {b : Vec ℂ} (hb : SteadyVec q b) :
    ∃ a : CoeffRow, ∀ k : F, k^5 = 1 →
      priceAt q k a = act (wave q y (k*v)) b := by
  obtain ⟨a₀,h₀⟩ := hb 0
  obtain ⟨a₁,h₁⟩ := hb 1
  obtain ⟨a₂,h₂⟩ := hb 2
  refine ⟨conv (spot (v*y 0)) a₀ + conv (spot (v*y 1)) a₁ +
    conv (spot (v*y 2)) a₂,fun k hk => ?_⟩
  simp only [map_add,product_price,h₀ k hk,h₁ k hk,h₂ k hk]
  simp only [priceAt,pair_spot,act,wave,mul_assoc]

/-- The multipliers 1,3,5 are square units in arithmetic
progression. Factoring one phase from each actual column
leaves an ordinary Vandermonde determinant. -/
theorem progression :
    br (wave q y v) (wave q y (3*v)) (wave q y (5*v)) =
    wave q y v 0 * wave q y v 1 * wave q y v 2 * vdm (wave q y (2*v)) := by
  have h₃ (i : Fin 3) : wave q y (3*v) i = wave q y v i * wave q y (2*v) i := by
    simp only [wave,← capWave_add]
    congr 1
    ring
  have h₅ (i : Fin 3) : wave q y (5*v) i = wave q y v i * (wave q y (2*v) i)^2 := by
    simp only [wave,pow_two,← capWave_add]
    congr 1
    ring
  simp only [br,h₃,h₅,vdm]
  ring

theorem progression_ne (hy : Clean y) (hv : v ≠ 0) :
    br (wave q y v) (wave q y (3*v)) (wave q y (5*v)) ≠ 0 := by
  have hz (i j : Fin 3) (he : y i ≠ y j) : wave q y (2*v) i ≠ wave q y (2*v) j :=
    fun e => he (mul_left_cancel₀ (mul_ne_zero (by decide : (2 : F) ≠ 0) hv)
      (wave_inj q e))
  have h₀ (i : Fin 3) : wave q y v i ≠ 0 := capWave_ne q _
  rw [progression]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (h₀ 0) (h₀ 1)) (h₀ 2)) ?_
  exact mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (hz 0 1 hy.1).symm)
      (sub_ne_zero.mpr (hz 0 2 hy.2.1).symm))
    (sub_ne_zero.mpr (hz 1 2 hy.2.2).symm)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
