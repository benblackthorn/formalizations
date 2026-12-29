module

public import Cyc22SquareKeelVacancyEquiv

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem positive_ten (q : ℂ) (p : Cell) :
    p∈positive q 10 ↔ p.1.card=10 ∧ p.2.card=10 ∧
      high p.2<high p.1 ∧ shared p.2<low p.1 ∧
      (block q p.1 p.2).rank<10 := by
  rw [positive,Finset.mem_filter,selected_original,selected_iff,firstTest]
  constructor
  · rintro ⟨⟨⟨e,f⟩,a⟩,r⟩
    exact ⟨a,e.symm.trans a,f.1,f.2,r⟩
  · rintro ⟨a,b,f,v,r⟩
    exact ⟨⟨⟨a.trans b.symm,f,v⟩,a⟩,r⟩

theorem strict_sizes {q : ℂ} {p : Cell} (h : p∈positive q 10) :
    1≤low p.1 ∧ low p.1<low p.2 ∧ low p.2≤5 := by
  obtain ⟨a,b,c,d,_⟩ := (positive_ten q p).mp h
  obtain ⟨u,_,_⟩ := figures p.1
  obtain ⟨v,w,_⟩ := figures p.2
  refine ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) d),?_,?_⟩
  · linarith only [a,b,c,u,v]
  · linarith only [b,v,w]

/-- Deficient width-ten cells with both low counts prescribed. -/
@[expose] noncomputable def slab (q : ℂ) (r s : ℕ) :=
  (positive q 10).filter fun p => low p.1=r ∧ low p.2=s

theorem in_slab (q : ℂ) (p : Cell) (r s : ℕ) :
    p∈slab q r s ↔ p∈positive q 10 ∧ low p.1=r ∧ low p.2=s := by
  rw [slab,Finset.mem_filter]

theorem slab_sizes {q : ℂ} {p : Cell} {r s : ℕ} (h : p∈slab q r s) :
    1≤r ∧ r<s ∧ s≤5 := by
  obtain ⟨m,rfl,rfl⟩ := (in_slab _ _ _ _).mp h
  exact strict_sizes m

end Tide
end Regular
end Grading
end Cyc22.Rect
