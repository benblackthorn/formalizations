module

public import Cyc22SquareTenCompress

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

variable {q : ℂ} {w : Frame.MapKey} {H Y M N : Finset Z} {d e : Z}

theorem Sample.flat (s : Sample q w H Y M N)
    (hq : IsPrimitiveRoot q 22) (cover : Covers M N 0 0)
    (size : 1 < H.card) (len : Y.card = 2) :
    Flat q w (signs M N) H Y := by
  intro i hi
  obtain ⟨z,u,v,act,_,b⟩ := s.restrict hq cover size (Finset.singleton_subset_iff.mpr hi)
    (by rw [Finset.card_singleton,len])
  obtain ⟨j,hj,x⟩ := act
  rw [Finset.mem_singleton] at hj
  subst j
  refine ⟨(u+v)/z i,fun h hh => ?_⟩
  rw [eq_div_iff x,mul_comm]
  simpa only [Finset.sum_singleton,ray,neg_zero,mul_zero,wave_zero,mul_one] using b h hh

theorem Sample.line (s : Sample q w H Y M N)
    (hq : IsPrimitiveRoot q 22) (cover : Covers M N 0 0)
    (size : 1 < H.card) (len : Y.card = 3) :
    Line q w (signs M N) H Y := by
  intro i hi j hj ij
  obtain ⟨l,m,u,v,act,_,b⟩ := s.pair hq cover size len hi hj ij
  refine ⟨l,m,u+v,act,fun h hh => ?_⟩
  simpa only [ray,neg_zero,mul_zero,wave_zero,mul_one] using b h hh

theorem Sample.holes (s : Sample q w H Y M N)
    (hq : IsPrimitiveRoot q 22) (cover : Covers M N d e)
    (hm : 0 ∈ M) (hn : 0 ∈ N) (size : 1 < H.card) (len : Y.card = 3) :
    Holes q w (signs M N) H Y d e := by
  intro i hi j hj ij
  obtain ⟨l,m,u,v,act,p,b⟩ := s.pair hq cover size len hi hj ij
  have inv : m = -l := eq_neg_of_add_eq_zero_left ((add_comm m l).trans (p hm hn))
  have nz : l ≠ 0 := by
    intro zero
    rw [zero,neg_zero] at inv
    exact act.elim (fun a => a zero) (fun a => a inv)
  refine ⟨u/l,v/l,fun h hh => ?_⟩
  apply mul_left_cancel₀ nz
  have t := b h hh
  rw [inv,neg_mul,←sub_eq_add_neg,←mul_sub] at t
  have clearDen (a b : ℂ) : l*(a/l*b) = a*b := by
    rw [←mul_assoc,mul_comm l,div_mul_cancel₀ a nz]
  rw [t,mul_add l,clearDen,clearDen]

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
