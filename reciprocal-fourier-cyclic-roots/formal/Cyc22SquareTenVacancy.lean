module

import Cyc22SquarePrimeCut
public import Cyc22SquareTenSample

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming split_zero → double_zero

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

variable {q : ℂ} {w : Frame.MapKey} {H Y M N : Finset Z} {a d e : Z}
  {y z : Ray11}

/-- Coverage of every residue except possibly the two given positions. -/
@[expose] def Covers (M N : Finset Z) (d e : Z) :=
  ∀ t : Z, t ≠ d → t ≠ e → t ∈ M ∨ t ∈ N

/-- First transform plus the signed second transform. -/
@[expose] noncomputable def remainder (q : ℂ) (w : Frame.MapKey) (M N : Finset Z)
    (y z : Ray11) : Ray11 :=
  fun t => ft q w y t + (signs M N t : ℂ)*ft q w z t

theorem Projected.closed (p : Projected q w H Y M N a y z) (cover : Covers M N d e)
    (t : Z) (td : t ≠ d) (te : t ≠ e) : remainder q w M N y z t = 0 := by
  unfold remainder signs
  by_cases m : t ∈ M
  · by_cases n : t ∈ N
    · obtain ⟨k,l⟩ := double_zero (p.plus t m) (p.minus t n)
      rw [k,l,mul_zero,add_zero]
    · simpa [m,n] using p.plus t m
  · have n := (cover t td te).resolve_left m
    simpa [m,n,sub_eq_add_neg] using p.minus t n

theorem vacant_sum (g : Ray11) (w : Frame.MapKey) (q : ℂ)
    (out : ∀ t : Z, t ≠ d → t ≠ e → g t = 0) :
    ∃ u v : ℂ, ∀ h : Z, back q w g h = u*ray q w h (-d)+v*ray q w h (-e) := by
  have r (h t : Z) : t*(-h) = h*(-t) := by ring
  by_cases de : d=e
  · subst e
    refine ⟨g d,0,fun h => ?_⟩
    rw [Sound.back,Finset.sum_eq_single d,zero_mul,add_zero,ray,r h d]
    · intro t _ td
      rw [out t td td,zero_mul]
    · simp
  · refine ⟨g d,g e,fun h => ?_⟩
    have sub : ({d,e}:Finset Z) ⊆ Finset.univ := Finset.subset_univ _
    have tr : (∑ t ∈ ({d,e}:Finset Z), g t * Sound.wave q w (t*(-h))) =
        back q w g h := by
      refine Finset.sum_subset sub ?_
      intro t _ nt
      simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at nt
      rw [out t nt.1 nt.2,zero_mul]
    rw [←tr,Finset.sum_insert (by simpa using de : d ∉ ({e}:Finset Z)),
      Finset.sum_singleton,r h d,r h e]; rfl

theorem back_remainder (hq : IsPrimitiveRoot q 22) (p : Projected q w H Y M N a y z)
    (h : Z) :
    back q w (remainder q w M N y z) h =
      11*y h + ∑ i ∈ Y, z i * cell q w (signs M N) h i := by
  have eq : back q w (remainder q w M N y z) h =
      back q w (ft q w y) h +
      ∑ t : Z, ((signs M N t : ℂ) * ft q w z t) * Sound.wave q w (t*(-h)) := by
    simp only [Sound.back,remainder,add_mul,Finset.sum_add_distrib]
  rw [eq,back_ft hq]
  apply congrArg (11*y h + ·)
  have all : (∑ i ∈ Y, z i * cell q w (signs M N) h i) =
      ∑ i : Z, z i * cell q w (signs M N) h i := by
    refine Finset.sum_subset (Finset.subset_univ Y) ?_
    intro i _ hi
    rw [p.outside i hi,zero_mul]
  rw [all]
  simp only [cell,scan,ray,ft,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  rw [show t*(-h) = h*(-t) by ring,mul_comm t i]
  ring

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
