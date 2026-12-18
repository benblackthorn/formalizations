module

public import ConductorDescent.Statements.Pairs
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Lists of letters and rotated cycles
-/

public section

namespace ConductorDescent.Boundary

universe u

/-- The standard generator of `μₖ` for positive `k`. -/
@[expose]
noncomputable def root (k : ℕ) : ℂ := Complex.exp (((2 : ℕ) : ℂ) * Real.pi * Complex.I / (k : ℂ))

/-- The multiset of entries, retaining every repetition. -/
@[expose]
noncomputable def rowBag {I : Type u} [Fintype I] (A : I → ℂ) : Multiset ℂ :=
  Finset.univ.val.map A

/-- The `q`th roots translated by the multiplier `θ`. -/
@[expose]
noncomputable def cycleBag (q : ℕ) (θ : ℂ) : Multiset ℂ :=
  rowBag (fun i : Fin q => θ * root q ^ i.val)

end ConductorDescent.Boundary
