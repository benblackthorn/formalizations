module

public import Cyc22DigitsLabelCentralFlatStencil
public import Cyc22DigitsLabelCentralFlatRuler

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Product of the two directed gaps. -/
abbrev spacing (u v y z : F) := (v-u)*(z-y)

theorem spacing_ne {u v y z : F} (huv : u ≠ v) (hyz : y ≠ z) :
    spacing u v y z ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr huv.symm) (sub_ne_zero.mpr hyz.symm)

variable {u v y z : F}

theorem same_labels (huv : u ≠ v) (hyz : y ≠ z) (r x : F) :
    (v-u)*y + spacing u v y z * (ruler v u r * ruler y z x) =
        (r-u)*y + (v-r)*x ∧
    (v-u)*y + spacing u v y z * (1+ruler v u r*(ruler y z x-1)) =
        (r-u)*z + (v-r)*x := by
  have h₁ : (v-u)*ruler v u r = v-r := by
    rw [← neg_sub u v,neg_mul,ruler_cancel huv.symm,neg_sub]
  have h₂ : (z-y)*(ruler y z x-1) = x-z := by
    rw [mul_sub,mul_one,ruler_cancel hyz]
    ring
  constructor
  · calc
      _ = (v-u)*y + ((v-u)*ruler v u r)*((z-y)*ruler y z x) := by unfold spacing; ring
      _ = _ := by rw [h₁,ruler_cancel hyz]; ring
  · calc
      _ = (v-u)*y + (v-u)*(z-y) +
          ((v-u)*ruler v u r)*((z-y)*(ruler y z x-1)) := by unfold spacing; ring
      _ = _ := by rw [h₁,h₂]; ring

theorem scaled_pulse (q : C22ProjectiveRoot) (huv : u ≠ v) (hyz : y ≠ z) (r x : F) :
    pulseAt q u y z r * capWave q ((v-r)*x) =
      capWave q ((v-u)*y) * viewAt q (spacing u v y z) (ruler y z x) (ruler v u r) := by
  obtain ⟨h₁,h₂⟩ := same_labels huv hyz r x
  rw [pulseAt,twin,mul_one,mul_neg_one,← sub_eq_add_neg,sub_mul,viewAt,mul_sub,
    ← capWave_add,← capWave_add,← capWave_add,← capWave_add,h₁,h₂]

theorem scaled_hole (q : C22ProjectiveRoot) (u v y z : F) :
    2 * pulseAt q u y z v =
      capWave q ((v-u)*y) * priceAt q (spacing u v y z) secondThreshold := by
  have he : capWave q ((v-u)*z) =
      capWave q ((v-u)*y) * capWave q (spacing u v y z) := by
    rw [← capWave_add]
    congr 1
    unfold spacing
    ring
  rw [pulseAt,twin,mul_one,mul_neg_one,he,second_price]
  ring

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
