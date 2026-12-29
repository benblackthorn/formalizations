module

public import Cyc22SquareTenGauss

public section

open RF.CyclicRootRoles.At22 renaming G → Site22
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound

/-- The two candidates have minority amplitudes over integers. Characteristic
zero is used to certify actual nonzero entries at the selected labels. -/
@[expose] def goodPulse (p : Frame.LayerPair) (z : Z → ℤ) (c : ℤ) (a : Z) : Prop :=
  z a = 1 ∧ (∀ i : Z, i ∉ p.2 → z i = 0) ∧
    ∀ h : Z, h ∈ p.1 → (∑ i : Z, z i * Chi.chi (i-h)) = c

/-- Grid pulse realized from the supplied line coefficients. -/
noncomputable def realizePulse (q : ℂ) (r k : Bool) (w : Frame.MapKey)
    (z : Z → ℤ) (c : ℤ) : Site22 → ℂ :=
  pulse q r k w (fun i => z i) c

/-- Affinely transformed position in the opposite parity layer. -/
@[expose] def pin (r : Bool) (w : Frame.MapKey) (a : Z) : Site22 :=
  Split.tag (!r) (Frame.aff w a)

variable {q : ℂ} {p : Frame.LayerPair} {z : Z → ℤ} {c : ℤ} {a : Z}

theorem pin_read (q : ℂ) (r k : Bool) (w : Frame.MapKey) (z : Z → ℤ)
    (c : ℤ) (a : Z) :
    realizePulse q r k w z c (pin r w a) = sign (!r) k * (11 * z a) := by
  have n : (!r) ≠ r := by cases r <;> decide
  rw [realizePulse,pulse,pin,rows_read,ite_eq_right n]; rfl

theorem pin_live (q : ℂ) (r k : Bool) (w : Frame.MapKey) (h : goodPulse p z c a) :
    realizePulse q r k w z c (pin r w a) ≠ 0 := by
  rw [pin_read,h.1]
  cases r <;> cases k <;> norm_num [Sound.sign,Cyc22.Rect.Grading.Regular.Singleton.factorBit]

theorem on_large (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey)
    (h : goodPulse p z c a) (i : Z) (hi : i ∈ p.1) :
    large q w (fun j => z j) c i = 0 := by
  have s := congrArg (fun n : ℤ => (n : ℂ)) (h.2.2 i hi)
  simp only [Int.cast_sum, Int.cast_mul] at s
  rw [large, backX_formula hq]
  simp only [X,s,sub_self]

theorem pulse_null (hq : IsPrimitiveRoot q 22) (r k : Bool) (w : Frame.MapKey)
    (h : goodPulse p z c a) :
    Short.Null q (Frame.put k splitZero) (Frame.put r (Frame.move w p))
      (realizePulse q r k w z c) := by
  refine ⟨fun e => pin_live q r k w h (congrFun e (pin r w a)), ?_,
    kills hq r k w (fun i => z i) c⟩
  intro j out
  have n : (!r) ≠ r := by cases r <;> decide
  rcases mapped_positions w r j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · have inside : i ∈ p.1 := by
      by_contra no
      apply out
      rw [← Split.in_layer, Frame.read_bit, ite_eq_left rfl, Finset.mem_compl]
      intro mem
      change Frame.aff w i ∈ p.1.image (Frame.aff w) at mem
      obtain ⟨u,hu,e⟩ := Finset.mem_image.mp mem
      exact no ((Frame.affine_inj w e) ▸ hu)
    erw [realizePulse,pulse,rows_read,ite_eq_left rfl,on_large hq w h i inside,mul_zero]
  · have no : i ∉ p.2 := by
      intro yes
      apply out
      rw [← Split.in_layer, Frame.read_bit, ite_eq_right n]
      exact Finset.mem_image_of_mem (Frame.aff w) yes
    change realizePulse q r k w z c (pin r w i) = 0
    erw [pin_read,h.2.1 i no,Int.cast_zero,mul_zero,mul_zero]

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
