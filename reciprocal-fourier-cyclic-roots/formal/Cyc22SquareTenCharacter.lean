module

public import Cyc22SquareTenSigns

public section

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
namespace Residue

variable {q : ℂ} {w : Frame.MapKey} {H Y M N : Finset Z}

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
  renaming tau_ne → gauss_live

theorem cell_char (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) (h y : Z) :
    cell q w Chi.chi h y = (Chi.entry h y : ℂ) * tau q w := by
  refine Eq.trans ?_ (character_sum q w (y-h))
  unfold cell scan ray
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [←Sound.wave_add hq,show h*(-t)+y*t=t*(y-h) by ring]; rfl

theorem opposite_char (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) (h y : Z) :
    cell q w (fun t => -Chi.chi t) h y = (Chi.entry h y : ℂ) * (-tau q w) := by
  rw [mul_neg,← cell_char hq]
  simp only [cell,scan,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]

theorem Classes.complex (p : Classes M N) (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ h y, cell q w (signs M N) h y = (Chi.entry h y : ℂ)*s := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have eq : signs pos11 neg11 = Chi.chi :=
      funext (by decide : ∀ t : Z, signs pos11 neg11 t = Chi.chi t)
    rw [eq]
    exact ⟨_,gauss_live hq w,cell_char hq w⟩
  · have eq : signs neg11 pos11 = fun t => -Chi.chi t :=
      funext (by decide : ∀ t : Z, signs neg11 pos11 t = -Chi.chi t)
    rw [eq]
    exact ⟨_,neg_ne_zero.mpr (gauss_live hq w),opposite_char hq w⟩

theorem Classes.bits (p : Classes M N) (k : Bool) :
    ∃ b : Bool, ocean k M N = Frame.put b splitZero := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨k,?_⟩
    have eq : ((pos11ᶜ,neg11) : Frame.LayerPair) = splitZero := by decide
    rw [ocean,eq]
  · refine ⟨!k,?_⟩
    ext i
    rcases positions k i with ⟨t,rfl⟩ | ⟨t,rfl⟩ <;>
      rw [ocean,←Split.in_layer,←Split.in_layer,Frame.read_bit,Frame.read_bit] <;>
      revert t <;> cases k <;> decide

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
