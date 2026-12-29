module

public import Cyc22DigitsLabelCentralFlatQuadSevenBlade

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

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

/-- Ordered evaluation functional on the original witness coordinates. -/
abbrev read (w v : Row ℂ) := ∑ i, v i * w i

variable {w a b c d : Row ℂ}

theorem kernel_zero (hw : w ≠ 0)
    (ha : read w a = 0) (hb : read w b = 0)
    (hc : read w c = 0) (hd : read w d = 0) :
    blade a b c d = 0 := by
  let M := Matrix.of ![a,b,c,d]
  by_contra hn
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hn)
  have hm : M.mulVec w = 0 := by
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  apply hw
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hu) (hm.trans M.mulVec_zero.symm)

theorem kill (w z x : Row ℂ) :
    read w (read w z • x - read w x • z) = 0 := by
  have scale (k : ℂ) (u : Row ℂ) : read w (k • u) = k * read w u := by
    unfold read
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [show read w (read w z • x - read w x • z) =
      read w (read w z • x) - read w (read w x • z) by
        unfold read
        simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib],
    scale,scale,mul_comm,sub_self]

theorem three_pivot (hw : w ≠ 0)
    (ha : read w a = 0) (hb : read w b = 0) (hc : read w c = 0) (z d : Row ℂ) :
    read w z * blade a b c d = read w d * blade a b c z := by
  have he := kernel_zero hw ha hb hc (kill w z d)
  rw [blade_sub,blade_smul,blade_smul] at he
  exact sub_eq_zero.mp he

theorem two_pivot (hw : w ≠ 0)
    (ha : read w a = 0) (hb : read w b = 0) {z : Row ℂ} (hz : read w z ≠ 0)
    (c d : Row ℂ) :
    read w z * blade a b c d =
      read w d * blade a b c z + read w c * blade a b z d := by
  have he := kernel_zero hw ha hb (kill w z c) (kill w z d)
  have hv : blade a b z z = 0 :=
    blade_zero _ _ _ _ (by decide : (2 : Fin 4) ≠ 3) rfl
  rw [blade_sub,blade_smul,blade_smul,blade_sub_first,blade_sub_first,
    blade_scale_first,blade_scale_first,blade_scale_first,blade_scale_first,hv] at he
  apply mul_left_cancel₀ hz
  apply sub_eq_zero.mp
  calc
    _ = read w z * (read w z * blade a b c d - read w c * blade a b z d) -
      read w d * (read w z * blade a b c z - read w c * 0) := by ring
    _ = 0 := he

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
