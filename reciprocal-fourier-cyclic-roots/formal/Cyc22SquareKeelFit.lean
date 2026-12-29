module

public import Cyc22SquareKeelOriginal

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

/-- Ordered pairs of nine-element subsets. -/
noncomputable def orderedNine : Finset Cell :=
  Finset.univ.filter (fun p => p.1.card=9 ∧ p.2.card=9)

theorem shape (p : Cell) :
    p ∈ orderedNine ↔ p.1.card=9 ∧ p.2.card=9 := by
  simp only [orderedNine,Finset.mem_filter,Finset.mem_univ,true_and]

theorem weak_fit (p : Cell) : Cover.Fits high shared p ↔ capacity p := by
  unfold Cover.Fits capacity
  rw [Nat.add_comm (shared p.1) (high p.2)]

/-- Equality on every pair; the right hand side of the rank comparison
uses the actual first width, not a constant on an unrelated carrier. -/
theorem receiver (q : ℂ) :
    Cover.Readout q high shared orderedNine (losses q 9) where
  shape := shape
  member := by
    intro p
    rw [raw_filter,shape,weak_fit,original_rank]
    constructor
    · rintro ⟨a,b,h,r⟩
      exact ⟨⟨a,b⟩,h,by rw [a]; exact r⟩
    · rintro ⟨⟨a,b⟩,h,r⟩
      exact ⟨a,b,h,by rw [a] at r; exact r⟩

end Keel

end Regular

end Grading

end Cyc22.Rect
