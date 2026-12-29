module

import Cyc22SixSingleCircle
public import Cyc22DigitsLabelCentralFlatJetDuoBack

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

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

/-- Third coordinate vector of a triple. -/
abbrev peg : Vec ℂ := ![0,0,1]

theorem peg_value (x z : Vec ℂ) :
    br x z peg = x 0*z 1-x 1*z 0 := by simp [peg,br]

/-- The first two physical entries already give a pivot
at every primitive root; denominators are used only here. -/
theorem duo_pivot (q : C22ProjectiveRoot) (hu : u ≠ v) (hy : y 0 ≠ y 1) :
    br (wave q y u) (wave q y v) peg ≠ 0 := by
  simp only [peg_value,wave,← capWave_add]
  intro hz
  have he := wave_inj q (sub_eq_zero.mp hz)
  apply mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hy)
  calc
    _ = (u*y 0+v*y 1)-(u*y 1+v*y 0) := by ring
    _ = 0 := sub_eq_zero.mpr he

theorem duo_axle (q : C22ProjectiveRoot) (hu : u ≠ v) (hy : Clean y) :
    axle (wave q y u) (wave q y v) ≠ 0 := by
  intro he
  apply duo_pivot q hu hy.1
  rw [br_rotate,← axle_eval,he,act_vanish]

theorem span_peg {x z a : Vec ℂ} (hp : br x z peg ≠ 0) :
    br x z a = 0 ↔ ∃ α β : ℂ, ∀ i, a i = α*x i+β*z i := by
  constructor
  · intro he
    refine ⟨br a z peg / br x z peg,br x a peg / br x z peg,fun i => ?_⟩
    apply mul_left_cancel₀ hp
    calc
      _ = br a z peg*x i+br x a peg*z i := by
        rw [populate x z peg a i,he,zero_mul,add_zero]
      _ = br a z peg / br x z peg * br x z peg * x i+
          br x a peg / br x z peg * br x z peg * z i := by
        rw [div_mul_cancel₀ _ hp,div_mul_cancel₀ _ hp]
      _ = _ := by ring
  rintro ⟨α,β,he⟩
  simp only [br,he]
  ring

theorem hole_span (q : C22ProjectiveRoot) (hk : h ≠ k) (ht : Clean t) (a : Vec ℂ) :
    br (wave q (-t) h) (wave q (-t) k) a = 0 ↔
      ∃ α β : ℂ, ∀ i, a i = α*wave q (-t) h i+β*wave q (-t) k i := by
  have hn : (-t) 0 ≠ (-t) 1 := by simpa only [ne_eq,Pi.neg_apply,neg_inj] using ht.1
  exact span_peg (duo_pivot q hk hn)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
