module

public import ConductorDescent.Applications.PooledProducts

/-!
# Conditions for the product tests

Every nonempty nonidentity bin uses at least two block products
and at least three slot incidences. With only two consecutive
products the outer blocks agree in size and marking.
-/

public section

namespace ConductorDescent.Pooled

/-- The conditions on a pair of six-slot words used in rejecting bins. -/
structure Admissible (u v : Word) : Prop where
  two : ∀ d, d ≠ 0 → (merged u v d).card = 0 ∨ 2 ≤ (merged u v d).card
  three : ∀ d, d ≠ 0 → slotBin u d + slotBin v d = 0 ∨ 3 ≤ slotBin u d + slotBin v d
  chain : ∀ r < 2, ∀ d, d ≠ 0 → ∀ i j k,
    merged u v d = {tag r (i, j), tag r (j, k)} →
    (i.val = 0 ↔ k.val = 0) ∧ number (row u v r) i.val = number (row u v r) k.val

/-- A pair with a common primitive label generator and two six-slot words. -/
structure Presentation (A B : CyclicTime 29 → ℂ) (ζ : ℂ) (u v : Word) : Prop where
  normalized : (A, B) ∈ normalizedPairs 125 (CyclicTime 29)
  root : IsPrimitiveRoot ζ 25
  left : MarkedRow A 5 ζ u
  right : MarkedRow B 5 ζ v

variable {A B : CyclicTime 29 → ℂ} {ζ : ℂ} {u v : Word} {r : ℕ}

theorem normalized_exchange (h : (A, B) ∈ normalizedPairs 125 (CyclicTime 29)) :
    (B, A) ∈ normalizedPairs 125 (CyclicTime 29) := by
  refine ⟨⟨h.1.2.1, h.1.1, fun t ht => ?_⟩, h.2.2, h.2.1⟩
  change autocorrelation B t + autocorrelation A t = _
  rw [add_comm]
  exact h.1.2.2 t ht

theorem Presentation.select (p : Presentation A B ζ u v) (hr : r < 2) :
    Presentation (row A B r) (row A B (1 - r)) ζ (row u v r) (row u v (1 - r)) := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · exact p
  exact ⟨normalized_exchange p.normalized, p.root, p.right, p.left⟩

theorem Presentation.split (p : Presentation A B ζ u v) : SplitPair 6 A B :=
  split_of_normalized (n := 2) (by simp [CyclicTime, ZMod.card]) p.normalized

end ConductorDescent.Pooled
