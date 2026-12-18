module

public import ConductorDescent.Applications.IntegerMotion
public import ConductorDescent.Statements.ResidueWords
import ConductorDescent.Applications.MotionCriterion
import ConductorDescent.Applications.MotionRigid

/-!
# Rigidity and stabilization are equivalent

The backward implication needs only the two bounded motions through
the smaller alphabets. The forward implication rules out every
nonconstant motion with a five-primary anchor.
-/

public section

namespace ConductorDescent

open Motion

theorem fixed_iff_rigid : StableFrom 2 ↔
    ∀ a : ℕ, ∀ A B : CyclicTime 29 → ℂ, ∀ U V : Heights,
      Family A B U V (5 ^ a) → (∀ i, U i = 0) ∧ (∀ i, V i = 0) := by
  refine ⟨fun h _ _ _ _ _ hf => stationary h hf, ?_⟩
  intro hr
  by_contra hn
  have impossible (a M : ℕ) (h : Mobile (5 ^ a) M) : False := by
    obtain ⟨A, B, U, V, hf, _, ⟨i, hi⟩, _⟩ := h
    exact hi (by rw [(hr a A B U V hf).1 i]; exact dvd_zero _)
  rcases failure_iff_motion.mp hn with h | h
  · exact impossible 1 12 h
  exact impossible 2 2 h

end ConductorDescent
