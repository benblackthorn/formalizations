module

import Cyc22SixSingleCircle
public import Cyc22PaleyBandSixResidueSignal

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming wave_separates → capWave_injective

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Residues

open Skew (node rot_mul rot_one)

variable (q : C22ProjectiveRoot) {a : F}

theorem phase_inj (ha : a ≠ 0) : Function.Injective (rotor q a) := by
  intro x y h
  have hz : x*a = y*a := capWave_injective q h
  exact mul_right_cancel₀ ha hz

theorem phase_plus (ha : a ≠ 0) (r : F) : rotor q a r + 1 ≠ 0 := by
  intro h
  have hr : rotor q a r = -1 := eq_neg_of_add_eq_zero_left h
  have hh : rotor q a (r+r) = rotor q a 0 := by
    rw [← rot_mul,hr,rot_one,neg_mul_neg,one_mul]
  have he : r+r = 0 := phase_inj q ha hh
  rw [← two_mul] at he
  have hz := (mul_eq_zero.mp he).resolve_left (by decide : (2:F) ≠ 0)
  rw [hz,rot_one] at h
  exact two_ne_zero (show (2:ℂ)=0 by simpa only [one_add_one_eq_two] using h)

theorem odd_distinct (ha : a ≠ 0) (r : F) (hr : r ≠ 3) :
    (rotor q a (-3) - rotor q a 3) - (rotor q a (-r) - rotor q a r) ≠ 0 := by
  have h : rotor q a (-3) ≠ rotor q a (-r) :=
    fun he => hr (by simpa only [neg_neg] using congrArg Neg.neg (phase_inj q ha he).symm)
  have hz := mul_ne_zero (sub_ne_zero.mpr h) (phase_plus q ha (3+r))
  rw [mul_add,sub_mul,rot_mul,rot_mul,show (-3:F)+(3+r) = r by ring,
    show -r+(3+r) = 3 by ring,mul_one] at hz
  intro he
  apply hz
  linear_combination he

theorem first_live (ha : a ≠ 0) (b : Bool) : entry (rotor q a) (sign b) 1 ≠ 0 := by
  rw [entry,mul_one,mul_one,mul_one,mul_one]
  cases b
  · intro he
    apply odd_distinct q ha (-1) (by decide)
    rw [neg_neg]
    rw [sign] at he
    linear_combination he
  · intro he
    apply odd_distinct q ha 1 (by decide)
    rw [sign] at he
    linear_combination he

theorem word_live (z k : F) {h d : F} (hh : h ≠ 0) (hd : d ≠ 0) (b : Bool) :
    word q z k h d (sign b) ≠ 0 := by
  intro he
  have hv := congrFun he (z+1*h)
  have off (i : F) (hi : (1:F) ≠ i) : syllable q z k h d (sign b) i (z+1*h) = 0 := by
    have hn : z+1*h ≠ z+i*h := fun h' => hi (affine_inj z hh h')
    exact ite_eq_right hn
  simp only [word,Pi.add_apply,off 3 (by decide),off 9 (by decide),
    off 5 (by decide),off 4 (by decide),add_zero,Pi.zero_apply] at hv
  rw [syllable,node,tip,fourPulse,SevenOne.point,ite_eq_left rfl] at hv
  exact mul_ne_zero (first_live q (mul_ne_zero hh hd) b) (capWave_ne q _) hv

end Residues

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
