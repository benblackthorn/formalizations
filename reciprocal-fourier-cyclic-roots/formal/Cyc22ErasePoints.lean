module

public import Cyc22EraseOpen
public import Mathlib.RingTheory.Ideal.Defs

public section

/- Every proper closed subscheme inside the zero cut meets an
   original point. At each such point, a function with value zero
   is zero in its local ring. The two conditions are independent. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure
open scoped BigOperators Classical
open scoped Classical

variable {S C : Type} [CommRing S] [Algebra ℂ S] [CommRing C] [Algebra ℂ C]

variable {ι : Type}

/-- Distinct simple points on the closed complement meeting every proper ideal there. -/
structure Boundary (g : S) (atPoint : ι → S →ₐ[ℂ] ℂ) : Prop where
  distinct : Function.Injective atPoint
  closed : ∀ i, atPoint i g = 0
  exhaustive : ∀ J : Ideal S, g ∈ J → (1 : S) ∉ J →
    ∃ i, ∀ s ∈ J, atPoint i s = 0
  simple : ∀ i (x : S), atPoint i x = 0 → ∃ s : S, atPoint i s ≠ 0 ∧ s*x = 0

variable {r : S →ₐ[ℂ] C} {g : S} {atPoint : ι → S →ₐ[ℂ] ℂ}

/- One lowers the annihilating power, not the nilpotence index of a. -/

end Cyc22.LengthInterface.Erasure
end
