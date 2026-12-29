module

public import Cyc22SquareKeelStrict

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

/-- Deficient admitted nine by nine cells with first high count eight. -/
@[expose] noncomputable def leading (q : ℂ) : Finset Cell :=
  (positive q 9).filter fun p => high p.1=8

theorem positive_nine (q : ℂ) (p : Cell) :
    p ∈ positive q 9 ↔ p.1.card=9 ∧ p.2.card=9 ∧
      high p.2 < high p.1 ∧ shared p.2 < low p.1 ∧
      (block q p.1 p.2).rank < 9 := by
  rw [positive,Finset.mem_filter,selected_original,selected_iff,firstTest]
  constructor
  · rintro ⟨⟨⟨e,f⟩,a⟩,r⟩
    exact ⟨a,e.symm.trans a,f.1,f.2,r⟩
  · rintro ⟨a,b,f,v,r⟩
    exact ⟨⟨⟨a.trans b.symm,f,v⟩,a⟩,r⟩

theorem to_raw {q : ℂ} {p : Cell} (h : p ∈ positive q 9) :
    p ∈ losses q 9 := by
  obtain ⟨u,r⟩ := Finset.mem_filter.mp h
  obtain ⟨s,a⟩ := (selected_original 9 p).mp u
  exact (raw_filter q p).mpr ⟨a,((selected_iff p).mp s).1.symm.trans a,
    selected_fit s,r⟩

end Keel

end Regular

end Grading

end Cyc22.Rect
