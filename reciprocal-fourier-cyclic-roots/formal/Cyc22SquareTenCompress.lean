module

import Cyc22SquarePrimeCut
public import Cyc22SquareTenActive
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

variable {q : ℂ} {w : Frame.MapKey} {H Y M N T : Finset Z} {a d e : Z}
  {y z : Ray11}

theorem Projected.shared (p : Projected q w H Y M N a y z)
    (hm : 0 ∈ M) (hn : 0 ∈ N) : (∑ i ∈ Y, z i) = 0 := by
  have orig := (double_zero (p.plus _ hm) (p.minus _ hn)).2
  have tr : (∑ i ∈ Y, z i) = ∑ i : Z, z i :=
    Finset.sum_subset (Finset.subset_univ Y) (fun i _ => p.outside i)
  rw [tr]
  simpa only [ft,zero_mul,wave_zero,mul_one] using orig

theorem delete_rest (sub : T ⊆ Y) (size : T.card + 1 = Y.card) :
    ∃ a ∈ Y, Y.erase a = T := by
  obtain ⟨a,ha⟩ := Finset.sdiff_nonempty_of_card_lt_card
    (show T.card < Y.card from by omega)
  obtain ⟨ay,at'⟩ := Finset.mem_sdiff.mp ha
  refine ⟨a,ay,(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact fun i hi => Finset.mem_erase.mpr
      ⟨fun eq => at' (eq ▸ hi),sub hi⟩
  · rw [Finset.card_erase_of_mem ay]
    omega

theorem Sample.restrict (s : Sample q w H Y M N)
    (hq : IsPrimitiveRoot q 22) (cover : Covers M N d e) (size : 1 < H.card)
    (sub : T ⊆ Y) (len : T.card + 1 = Y.card) :
    ∃ (z : Ray11) (u v : ℂ), (∃ i ∈ T, z i ≠ 0) ∧
      (0 ∈ M → 0 ∈ N → (∑ i ∈ T, z i) = 0) ∧
      ∀ h ∈ H, (∑ i ∈ T, z i * cell q w (signs M N) h i) =
        u*ray q w h (-d) + v*ray q w h (-e) := by
  obtain ⟨a,ha,eq⟩ := delete_rest sub len
  obtain ⟨y,z,p⟩ := s a ha
  obtain ⟨u,v,r⟩ := p.relation hq cover size
  refine ⟨z,u,v,?_,?_,?_⟩
  · obtain ⟨i,hi,live⟩ := r.survives
    rw [←eq]
    exact ⟨i,Finset.mem_erase.mpr ⟨fun e => live (e.symm ▸ p.erase),hi⟩,live⟩
  · intro m n
    rw [←eq,Finset.sum_erase Y p.erase]
    exact p.shared m n
  · intro h hh
    rw [←eq,Finset.sum_erase Y (a:=a) (f:=fun i => z i * cell q w (signs M N) h i)
      (by rw [p.erase,zero_mul])]
    exact r.link h hh

theorem Sample.pair (s : Sample q w H Y M N)
    (hq : IsPrimitiveRoot q 22) (cover : Covers M N d e) (size : 1 < H.card)
    (len : Y.card = 3) {i j : Z} (hi : i ∈ Y) (hj : j ∈ Y) (ij : i ≠ j) :
    ∃ l m u v : ℂ, (l ≠ 0 ∨ m ≠ 0) ∧ (0 ∈ M → 0 ∈ N → l + m = 0) ∧
      ∀ h ∈ H, l * cell q w (signs M N) h i + m * cell q w (signs M N) h j =
        u*ray q w h (-d) + v*ray q w h (-e) := by
  have sub : ({i,j}:Finset Z) ⊆ Y := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  obtain ⟨z,u,v,act,c,b⟩ := s.restrict hq cover size sub (by rw [Finset.card_pair ij,len])
  refine ⟨z i,z j,u,v,?_,fun hm hn => ?_,fun h hh => ?_⟩
  · obtain ⟨x,hx,xn⟩ := act
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact .inl xn
    · exact .inr xn
  · simpa only [Finset.sum_pair ij] using c hm hn
  · simpa only [Finset.sum_pair ij] using b h hh

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
