module

public import Cyc22DigitsLabelChart
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis
import Mathlib.Algebra.CharP.Defs

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {w : K}

/-- Reduce the actual integral generator to W, not to a selected
primitive element of a residue field. -/
theorem to_chart [IsCyclotomicExtension {11} ℚ K] (hw : IsPrimitiveRoot w 11) :
    ∃ A : Digits.Residue ((11 : 𝓞 K)^3) →+* Chart,
      A (Digits.project ((11 : 𝓞 K)^3) hw.toInteger) = W := by
  have hm : minpoly ℤ hw.integralPowerBasis.gen = Polynomial.cyclotomic 11 ℤ := by
    rw [hw.integralPowerBasis_gen,← NumberField.RingOfIntegers.minpoly_coe]
    exact (Polynomial.cyclotomic_eq_minpoly hw (by decide)).symm
  have hp : Polynomial.aeval W (minpoly ℤ hw.integralPowerBasis.gen) = 0 := by
    rw [hm,root_over_int]
  let g := hw.integralPowerBasis.lift W hp
  have hz : g.toRingHom ((11 : 𝓞 K)^3) = 0 := by
    rw [map_pow,map_ofNat,modulus_chart]
  let I := Ideal.span ({(11 : 𝓞 K)^3} : Set (𝓞 K))
  have hI : ∀ a, a ∈ I → g.toRingHom a = 0 := by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,hz,zero_mul]
  refine ⟨Ideal.Quotient.lift I g.toRingHom hI,?_⟩
  change g hw.toInteger = W
  rw [← hw.integralPowerBasis_gen]
  exact PowerBasis.lift_gen _ _ hp

/-- The reverse map is independently defined by polynomial evaluation.
This direction is needed to conclude exact vanishing from the chart. -/
theorem from_chart (hw : IsPrimitiveRoot w 11) :
    ∃ B : Chart →+* Digits.Residue ((11 : 𝓞 K)^3),
      B W = Digits.project ((11 : 𝓞 K)^3) hw.toInteger := by
  let z := (11 : 𝓞 K)^3
  let ρ := Digits.project z
  have hc : ringChar (Digits.Residue z) ∣ (11 : ℕ)^3 := by
    apply (ringChar.spec _ _).mp
    have h : ρ ((11 : 𝓞 K)^3) = 0 := (Digits.project_zero z z).mpr (dvd_refl z)
    rw [map_pow,map_ofNat] at h
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact h
  let i : ZMod 1331 →+* Digits.Residue z := ZMod.castHom hc _
  have hr : (Polynomial.cyclotomic 11 (𝓞 K)).eval hw.toInteger = 0 :=
    (Polynomial.isRoot_cyclotomic_iff_charZero (by decide : 0 < 11)).mpr
      hw.toInteger_isPrimitiveRoot
  have h : Phi.eval₂ i (ρ hw.toInteger) = 0 := by
    rw [← Polynomial.eval_map,Phi,Polynomial.map_cyclotomic,
      Polynomial.cyclotomic.eval_apply,hr,map_zero]
  exact ⟨AdjoinRoot.lift i (ρ hw.toInteger) h,AdjoinRoot.lift_root h⟩

end C22Digits

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
