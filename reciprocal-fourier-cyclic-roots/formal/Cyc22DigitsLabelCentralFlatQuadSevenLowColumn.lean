module

public import Cyc22DigitsLabelCentralFlatQuadSevenQuartic

import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth Unwind

variable {y : Quartet} (hy : Separated y) (hm : mass (slots y) = 0)
include hy

theorem fraction_start (j : Fin 4) : fraction y j 0 = 1 := by
  have hj := j.isLt
  rw [fraction,Nat.add_zero,reader_start hy j (by omega),ite_eq_left rfl]
  exact div_self (unit_fact (by omega))

theorem fraction_below (j : Fin 4) {n : ℕ} (hn : 0 < n) (hl : j.val+n ≤ 3) :
    fraction y j n = 0 := by
  rw [fraction,reader_start hy j hl,ite_eq_right (by omega : j.val+n ≠ j.val),zero_div]

include hm

theorem fraction_next (j : Fin 4) : fraction y j 1 = 0 := by
  by_cases h : j.val+1 ≤ 3
  · exact fraction_below hy j (by decide) h
  have hj : j = 3 := Fin.ext (by change j.val = 3; omega)
  subst j
  change measure4 y (reader y 3) (0+4) / ((4:ℕ).factorial : F) = 0
  rw [read_recur hm,reader_start hy _ (by decide : 0+2 ≤ 3),
    reader_start hy _ (by decide : 0+1 ≤ 3),reader_start hy _ (by decide : 0 ≤ 3)]
  norm_num

theorem fraction_two : fraction y 2 2 = alpha (moments (slots y)) := by
  change measure4 y (reader y 2) (0+4) / ((4:ℕ).factorial : F) = _
  rw [read_recur hm,reader_start hy _ (by decide : 0+2 ≤ 3),
    reader_start hy _ (by decide : 0+1 ≤ 3),reader_start hy _ (by decide : 0 ≤ 3)]
  rw [div_eq_mul_inv]
  have h : (((2:ℕ).factorial : F) * ((4:ℕ).factorial : F)⁻¹) = 1 := by
    rw [← div_eq_mul_inv]; apply (div_eq_iff _).mpr <;> decide
  change (_ * (if 2 = 2 then ((2:ℕ).factorial : F) else 0) +
    _ * (if 1 = 2 then ((2:ℕ).factorial : F) else 0) -
    _ * (if 0 = 2 then ((2:ℕ).factorial : F) else 0)) * _ = _
  simp only [ite_true,ite_eq_right (by decide : 1 ≠ 2),ite_eq_right (by decide : 0 ≠ 2),
    mul_zero,add_zero,sub_zero,mul_assoc,h,mul_one]

theorem fraction_three : fraction y 3 2 = 5 * alpha (moments (slots y)) := by
  change measure4 y (reader y 3) (1+4) / ((5:ℕ).factorial : F) = _
  rw [read_recur hm,reader_start hy _ (by decide : 1+2 ≤ 3),
    reader_start hy _ (by decide : 1+1 ≤ 3),reader_start hy _ (by decide : 1 ≤ 3)]
  rw [div_eq_mul_inv]
  have h : (((3:ℕ).factorial : F) * ((5:ℕ).factorial : F)⁻¹) = 5 := by
    rw [← div_eq_mul_inv]; apply (div_eq_iff _).mpr <;> decide
  change (_ * (if 3 = 3 then ((3:ℕ).factorial : F) else 0) +
    _ * (if 2 = 3 then ((3:ℕ).factorial : F) else 0) -
    _ * (if 1 = 3 then ((3:ℕ).factorial : F) else 0)) * _ = _
  simp only [ite_true,ite_eq_right (by decide : 2 ≠ 3),ite_eq_right (by decide : 1 ≠ 3),
    mul_zero,add_zero,sub_zero,mul_assoc,h]
  rw [mul_comm]

theorem low_grid (x : Row F) (i j : Fin 4) :
    Trio (localGrid x y i j) (Matrix.vandermonde x i j) 0
      (fraction y j 2 * (x i)^(j.val+2)) := by
  rw [localGrid,Matrix.of_apply,localEntry,Matrix.vandermonde_apply]
  constructor
  · rw [packet_get _ (by decide : 0 ≤ 6),fraction_start hy,one_mul,Nat.add_zero]
  · rw [packet_get _ (by decide : 1 ≤ 6),fraction_next hy hm,zero_mul]
  exact packet_get _ (by decide : 2 ≤ 6)

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
