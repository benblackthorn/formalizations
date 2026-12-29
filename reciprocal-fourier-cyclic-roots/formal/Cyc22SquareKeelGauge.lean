module

public import Cyc22SquareKeelMotion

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

open Cyc22.Eleven.Fixture.Transport hiding Code

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

/-- Nonzero slope indexed by one of the first five positive residues. -/
@[expose] def halfSpan (i : Fin 5) : Key := ((i.val+1:ℕ):Key)
/-- Nonzero slope indexed by one of all ten positive residues. -/
@[expose] def fullSpan (i : Fin 10) : Key := ((i.val+1:ℕ):Key)

theorem half_nz : ∀ i,halfSpan i≠0 := by decide +kernel
theorem full_nz : ∀ i,fullSpan i≠0 := by decide +kernel

theorem half_cover : ∀ d : Key,d≠0 → ∃ i,halfSpan i=d ∨ halfSpan i= -d := by decide +kernel
theorem full_cover : ∀ d : Key,d≠0 → ∃ i,fullSpan i=d := by decide +kernel
theorem half_rigid : ∀ i j,halfSpan i=halfSpan j ∨ halfSpan i= -halfSpan j → i=j := by decide
theorem full_rigid : ∀ i j,fullSpan i=fullSpan j → i=j := by decide +kernel

/-- Parity, translation and one of five slope choices. -/
abbrev HalfFrame := Bool × Key × Fin 5
/-- Parity, translation and one of ten slope choices. -/
abbrev FullFrame := Bool × Key × Fin 10

/-- Affine map of a frame with restricted slope. -/
@[expose] def halfMap (x : HalfFrame) : Code := (x.2.1,⟨halfSpan x.2.2,half_nz _⟩)
/-- Affine map of a frame with unrestricted nonzero slope. -/
@[expose] def fullMap (x : FullFrame) : Code := (x.2.1,⟨fullSpan x.2.2,full_nz _⟩)

theorem unordered {a b c d : Key} (ne : a≠b)
    (eq : ({a,b}:Finset Key)={c,d}) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have u : a=c ∨ a=d := by
    have h : a∈({c,d}:Finset Key) := by rw [←eq]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  have v : b=c ∨ b=d := by
    have h : b∈({c,d}:Finset Key) := by rw [←eq]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  rcases u with h|h
  · exact .inl ⟨h,v.resolve_left (fun k => ne (h.trans k.symm))⟩
  · exact .inr ⟨h,v.resolve_right (fun k => ne (h.trans k.symm))⟩

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
