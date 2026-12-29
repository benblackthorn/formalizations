module

public import Cyc22SquareKeelPin

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem clear_recover {M N : Finset Key} (h : (M∩N).card=0) :
    (((M∪N)ᶜ)∪N)ᶜ=M := by
  ext t
  simp only [Finset.mem_compl,Finset.mem_union]
  constructor
  · intro k
    by_contra no
    exact k (.inl (fun e => no (e.resolve_right (fun r => k (.inr r)))))
  · intro hit d
    rcases d with n|n
    · exact n (.inl hit)
    · have w := Finset.mem_inter.mpr ⟨hit,n⟩
      rw [Finset.card_eq_zero.mp h] at w
      exact Finset.notMem_empty _ w

theorem common_recover {M N : Finset Key} (h : M∩N={0}) :
    insert 0 (((M∪N)ᶜ)∪N)ᶜ=M := by
  ext t
  simp only [Finset.mem_insert,Finset.mem_compl,Finset.mem_union]
  constructor
  · rintro (rfl|k)
    · exact (Finset.mem_inter.mp (show (0:Key)∈M∩N by rw [h]; simp)).1
    · by_contra no
      exact k (.inl (fun e => no (e.resolve_right (fun r => k (.inr r)))))
  · intro hit
    by_cases n : t∈N
    · have z := Finset.mem_inter.mpr ⟨hit,n⟩
      rw [h,Finset.mem_singleton] at z
      exact .inl z
    · exact .inr (fun e => n (e.resolve_left (fun k => k (.inl hit))))

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
