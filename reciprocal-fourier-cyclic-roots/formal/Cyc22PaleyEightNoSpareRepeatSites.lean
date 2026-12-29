module

import Cyc22PaleyEightNoSpareOverlap
public import Cyc22PaleyEightNoSpareRepeatChart

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace Repeated

open FiveCut FourCut

/-- Column residues in the second block outside the first. -/
abbrev outer (C D : Keys) := D \ C
/-- Residues missing from the two repeated column blocks. -/
abbrev holes (C D : Keys) := (C ∪ D)ᶜ

variable {q : C22ProjectiveRoot} {X C D : Keys} {A B : Signal}

theorem Fixed.z (f : Fixed q X C D A B) : (0:F) ∈ C ∩ D := by
  rw [f.together]
  exact Finset.mem_singleton_self _

theorem Fixed.both (f : Fixed q X C D A B) :
    ft q (A+B) 0 = 0 ∧ ft q (A-B) 0 = 0 :=
  ⟨f.w.plus _ (Finset.mem_inter.mp f.z).1,f.w.minus _ (Finset.mem_inter.mp f.z).2⟩

theorem Fixed.cover (f : Fixed q X C D A B) : (C ∪ D).card = 8 := by
  have n := Finset.card_union_add_card_inter C D
  rw [f.c,f.d,f.together,Finset.card_singleton] at n
  omega

theorem Fixed.outer_size (f : Fixed q X C D A B) : (outer C D).card = 3 := by
  have n := Finset.card_sdiff_add_card_inter D C
  rw [Finset.inter_comm,f.together,Finset.card_singleton,f.d] at n
  unfold outer
  omega

theorem Fixed.missing_size (f : Fixed q X C D A B) : (holes C D).card = 3 := by
  rw [holes,Finset.card_compl,ZMod.card,f.cover]

theorem Fixed.away (f : Fixed q X C D A B) {x : F} (v : x ∈ outer C D) :
    x ≠ 0 ∧ x ∉ holes C D := by
  obtain ⟨u,w⟩ := Finset.mem_sdiff.mp v
  exact ⟨fun h => w (h.symm ▸ (Finset.mem_inter.mp f.z).1),
    fun h => Finset.mem_compl.mp h (Finset.mem_union_right _ u)⟩

theorem Fixed.vacant (f : Fixed q X C D A B) :
    (Xᶜ).card = 5 := by rw [Finset.card_compl,ZMod.card,f.x]

theorem Fixed.silent (f : Fixed q X C D A B) {x : F} (u : x ∈ Xᶜ) :
    (A+B) x = 0 := by
  by_contra h
  exact Finset.mem_compl.mp u
    ((Finset.mem_union.mp (row_union f.w x h)).elim id (fun z => f.inside z))

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
