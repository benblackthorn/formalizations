module

public import ConductorDescent.Applications.MotionOrientation
public import ConductorDescent.Applications.MotionProjectors
import ConductorDescent.Applications.MotionRecovery
import ConductorDescent.Applications.MotionSwap
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Two independent orientation bits

Each projection kills one of the two nonprincipal orbit
representatives. Use the orientation equation from the other
one. Together with the principal zero these equations recover
the projected word at every time site.
-/

public section

namespace ConductorDescent.Motion

/-- Two linear systems with one choice of orientation each. -/
@[expose]
def Projected (U V : Heights) (u v : ResidueWord) : Prop :=
  ∀ p, ∃ b, convolution (projector p) (discrepancy U V u v b) = 0

theorem Pencil.projected {U V : Heights} {u v : ResidueWord} (h : Pencil U V u v) :
    Projected U V u v := by
  have : NeZero (↑(29 : ℕ) : ZMod 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot
    (AlgebraicClosure (ZMod 5)) 29
  intro p
  rcases hat_projector hω p with hp | hp
  · obtain ⟨b, hb⟩ := h.orientation hω 2
    refine ⟨b, three_chars hω ?_ ?_ ?_⟩
    · rw [hat_product hω, hat_projector_zero, zero_mul]
    · rw [hat_product hω, hp, zero_mul]
    rw [hat_product hω, hb, mul_zero]
  obtain ⟨b, hb⟩ := h.orientation hω 1
  refine ⟨b, three_chars hω ?_ ?_ ?_⟩
  · rw [hat_product hω, hat_projector_zero, zero_mul]
  · rw [hat_product hω, hb, mul_zero]
  rw [hat_product hω, hp, zero_mul]

end ConductorDescent.Motion
