module

public import Cyc22SquareKeelPrice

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

/-- Deficient admitted nine by nine cells with prescribed high counts on both sides. -/
@[expose] noncomputable def tier (q : ℂ) (a b : ℕ) : Finset Cell :=
  (positive q 9).filter fun p => high p.1=a ∧ high p.2=b

theorem tier_read (q : ℂ) (p : Cell) (a b : ℕ) :
    p∈tier q a b ↔ p∈positive q 9 ∧ high p.1=a ∧ high p.2=b := by
  rw [tier,Finset.mem_filter]

theorem senses {q : ℂ} {p : Cell} (h : p∈positive q 9) :
    high p.1 = 8 ∨ (high p.1=7 ∧ high p.2=6) ∨
      (high p.1=7 ∧ high p.2=5) ∨ (high p.1=6 ∧ high p.2=5) := by
  obtain ⟨a,b,c,d,_⟩ := (positive_nine q p).mp h
  obtain ⟨u,_,_⟩ := figures p.1
  obtain ⟨v,w,_⟩ := figures p.2
  omega

end Keel

end Regular

end Grading

end Cyc22.Rect
