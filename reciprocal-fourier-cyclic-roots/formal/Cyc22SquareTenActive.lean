module

public import Cyc22SquareTenVacancy

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming CoeffRow → Signs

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

variable {q : ℂ} {w : Frame.MapKey} {H Y M N : Finset Z} {a d e : Z}
  {y z : Ray11}

theorem wave_inj (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) :
    Function.Injective (Sound.wave q w) := by
  intro x y eq
  by_contra no
  apply wave_ne hq w (sub_ne_zero.mpr no)
  rw [sub_eq_add_neg,Sound.wave_add hq,eq,←Sound.wave_add hq,add_neg_cancel,Sound.wave_zero]

theorem distinct_columns (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey)
    {s t : Z} (st : s ≠ t) (de : d ≠ e) :
    ray q w s (-d)*ray q w t (-e) - ray q w s (-e)*ray q w t (-d) ≠ 0 := by
  intro h
  have eq := sub_eq_zero.mp h
  simp only [ray,←Sound.wave_add hq] at eq
  have u := wave_inj hq w eq
  apply mul_ne_zero (sub_ne_zero.mpr st) (sub_ne_zero.mpr de)
  rw [show (s-t)*(d-e) = (s*(-e)+t*(-d))-(s*(-d)+t*(-e)) by ring,u,sub_self]

theorem separated (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) (d e : Z)
    {u v : ℂ} {s t : Z} (st : s ≠ t)
    (hs : u*ray q w s (-d)+v*ray q w s (-e)=0)
    (ht : u*ray q w t (-d)+v*ray q w t (-e)=0) (h : Z) :
    u*ray q w h (-d)+v*ray q w h (-e)=0 := by
  by_cases same : d=e
  · subst e
    rw [←add_mul] at hs ⊢
    rw [(mul_eq_zero.mp hs).resolve_right (Short.wave_nz hq w _),zero_mul]
  by_cases no : u ≠ 0 ∨ v ≠ 0
  · exact False.elim (distinct_columns hq w st same (cancel_minor no hs ht))
  simp only [not_or,not_not] at no
  rw [no.1,no.2,zero_mul,zero_mul,add_zero]

/-- Nonzero relation on the surviving short columns modulo the two hole characters. -/
structure ShortRelation (q : ℂ) (w : Frame.MapKey) (H Y : Finset Z)
    (σ : Signs) (a d e : Z) (z : Ray11) (u v : ℂ) : Prop where
  survives : ∃ i ∈ Y, z i ≠ 0
  deleted : z a = 0
  link : ∀ h ∈ H, (∑ i ∈ Y, z i * cell q w σ h i) =
    u*ray q w h (-d)+v*ray q w h (-e)

theorem Projected.relation (p : Projected q w H Y M N a y z)
    (hq : IsPrimitiveRoot q 22) (cover : Covers M N d e) (size : 1 < H.card) :
    ∃ u v, ShortRelation q w H Y (signs M N) a d e z u v := by
  obtain ⟨u,v,g⟩ := vacant_sum _ w q (p.closed cover)
  have both (h : Z) := (back_remainder hq p h).symm.trans (g h)
  refine ⟨u,v,?_,p.erase,fun h hh => ?_⟩
  · by_contra bad
    have zero (i : Z) : z i = 0 := by
      by_cases hi : i ∈ Y
      · by_contra n
        exact bad ⟨i,hi,n⟩
      exact p.outside i hi
    have eq (h : Z) : 11*y h = u*ray q w h (-d)+v*ray q w h (-e) := by
      simpa only [zero,zero_mul,Finset.sum_const_zero,add_zero] using both h
    have r (h : Z) (hh : h ∈ H) : u*ray q w h (-d)+v*ray q w h (-e) = 0 := by
      rw [←eq h,p.absent h hh,mul_zero]
    obtain ⟨s,hs,t,ht,st⟩ := Finset.one_lt_card.mp size
    apply p.nontrivial
    refine ⟨fun h => ?_,zero⟩
    have uz := (eq h).trans (separated hq w d e st (r s hs) (r t ht) h)
    exact (mul_eq_zero.mp uz).resolve_left (by norm_num)
  · simpa only [p.absent h hh,mul_zero,zero_add] using both h

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
