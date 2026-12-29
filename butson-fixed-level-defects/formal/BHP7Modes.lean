module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Complex.Norm

public section

/-! A family of operators, with a *common* plus and minus space.
No assumption that the operators commute, or that all their eigenvalues
are signs. The conditions include both orders of the same pair. -/

noncomputable section
namespace Butson.EightGap

variable {U E : Type} [Fintype E] (B : U → Matrix E E ℂ)

/-- Simultaneous eigenspace of the given family at eigenvalue `e`. -/
@[expose] def mode (e : ℂ) : Submodule ℂ (E → ℂ) where
  carrier := {v | ∀ u, (B u).mulVec v = e • v}
  zero_mem' := by
    intro u
    rw [Matrix.mulVec_zero, smul_zero]
  add_mem' := by
    intro v w hv hw u
    rw [Matrix.mulVec_add, hv u, hw u, smul_add]
  smul_mem' := by
    intro c v hv u
    rw [Matrix.mulVec_smul, hv u, smul_comm]

theorem plus (v : mode B 1) (u : U) : (B u).mulVec v.val = v.val :=
  (v.property u).trans (one_smul ℂ _)

theorem minus (v : mode B (-1)) (u : U) : (B u).mulVec v.val = -v.val :=
  (v.property u).trans (by rw [neg_smul, one_smul])

/-- Arrays whose opposite outer blocks are interchanged by each operator. -/
@[expose] def joint (J : Type) : Submodule ℂ (J → J → E → ℂ) where
  carrier := {X | ∀ a b u, (B u).mulVec (X b a) = X a b}
  zero_mem' := by
    intro a b u
    exact Matrix.mulVec_zero (B u)
  add_mem' := by
    intro X Y hx hy a b u
    exact (Matrix.mulVec_add (B u) (X b a) (Y b a)).trans
      (congrArg₂ (· + ·) (hx a b u) (hy a b u))
  smul_mem' := by
    intro c X hx a b u
    exact (Matrix.mulVec_smul (B u) c (X b a)).trans (congrArg (c • ·) (hx a b u))

variable {J : Type}

/-- Each diagonal outer block belongs to the common fixed space. -/
@[expose] def diagMode (X : joint B J) (a : J) : mode B 1 :=
  ⟨X.val a a, fun u => (X.property a a u).trans (one_smul ℂ _).symm⟩

/-- Sum and difference of opposite blocks in the plus and minus eigenspaces. -/
@[expose] def edgeModes (X : joint B J) (a b : J) : mode B 1 × mode B (-1) := by
  refine (⟨X.val a b + X.val b a, ?_⟩, ⟨X.val a b - X.val b a, ?_⟩)
  · intro u
    rw [Matrix.mulVec_add, X.property b a u, X.property a b u, one_smul, add_comm]
  · intro u
    rw [Matrix.mulVec_sub, X.property b a u, X.property a b u, neg_smul,
      one_smul, neg_sub]

end Butson.EightGap
end
