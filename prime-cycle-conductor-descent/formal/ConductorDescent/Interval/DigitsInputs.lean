module

public import ConductorDescent.Interval.DigitsCount
import ConductorDescent.Interval.TimeCycles

/-!
# Admissible exponent arrays

The row and lag conditions on exponents are uniformity of
counts inside a grade. The two row origins and the two
corrections are never discarded.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u}

/-- Adjoin one occurrence of the zero exponent. -/
@[expose]
def adjoin (e : G → Fin 49) : Option G → Fin 49 := fun i => i.elim 0 e

variable [Group G]

/-- Exponent differences at a right lag. -/
@[expose]
def diff (e : G → Fin 49) (t x : G) : Fin 49 := e x - e (x * t)

/-- Both difference arrays and their two corrections. -/
@[expose]
def pooled (a b : G → Fin 49) (t : G) : Option G ⊕ Option G → Fin 49 :=
  Sum.elim (adjoin (diff a t)) (adjoin (diff b t))

omit [Group G] in
theorem adjoin_phase (e : G → Fin 49) (i : Option G) :
    completedRow (phase ∘ e) i = phase (adjoin e i) := by
  cases i
  · exact phase_zero.symm
  · rfl

theorem pooled_phase (a b : G → Fin 49) (t : G) (i : Option G ⊕ Option G) :
    correctedList (phase ∘ a) (phase ∘ b) t i = phase (pooled a b t i) := by
  rcases i with (_ | x) | (_ | x)
  · exact phase_zero.symm
  · exact (phase_sub _ _).symm
  · exact phase_zero.symm
  · exact (phase_sub _ _).symm

variable [Fintype G] {a b : G → Fin 49}

/-- The exact occurrence tests for two named exponent arrays. -/
@[expose]
def Admissible (a b : G → Fin 49) : Prop :=
  (∃ m, Uniform (adjoin a) m) ∧ (∃ m, Uniform (adjoin b) m) ∧
    ∀ t : G, t ≠ 1 → ∃ m, Uniform (pooled a b t) m

theorem admissible (n : Fintype.card G = 27)
    (pair : (phase ∘ a, phase ∘ b) ∈ normalizedPairs 49 G) :
    Admissible a b := by
  have least : 7 = Nat.minFac 49 :=
    ((by decide : Nat.Prime 7).pow_minFac (by decide : 2 ≠ 0)).symm
  obtain ⟨l, r, lag⟩ := Time.cycles ⟨24, by decide⟩ least n pair
  exact ⟨uniform l (adjoin_phase _), uniform r (adjoin_phase _),
    fun t ne => uniform (lag t ne) (pooled_phase _ _ _)⟩

end ConductorDescent.Interval.Digits
