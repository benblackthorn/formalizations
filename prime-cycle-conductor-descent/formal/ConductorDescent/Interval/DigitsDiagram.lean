module

public import ConductorDescent.Interval.DigitsCorners
public import ConductorDescent.Interval.DigitsCapacity

/-!
# The tables on a quotient of order three

The clock condition sees all colours. The support condition
uses the lower bound from each rectangle separately.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

/-- Three populations at the positions reached by a fixed lag. -/
@[expose]
def triple (D : Strip) (i : Fin 7) (h : Nine.Three) : Nine.Triple :=
  (D (1 * h) i, D (Multiplicative.ofAdd 1 * h) i, D (Multiplicative.ofAdd 2 * h) i)

/-- Support requirement at each grade difference. -/
@[expose]
def Covers (D E : Strip) : Prop :=
  ∀ d, d ≠ 0 → ∀ (i : Fin 7) (h : Nine.Three),
    7 * Nine.minSix (Nine.column (triple D i 1) (triple D (i - d) h)) ≤
      mass D h d + mass E h d

/-- All tests used on the quotient of order three. -/
structure Diagram (A B : Grid) (D E : Strip) (p : Shape) : Prop where
  left : Frame 9 (counts p.1 1) A D
  right : Frame 9 (counts p.2 1) B E
  projected : ∃ m : Nine.Three → Fin 7 → ℕ,
    Projected 9 A B (fun y j => m y (grade j)) ∧ Projected 9 D E (fun y d => m y d * 7)
  weighted : ∀ y, (∑ d, (mass D y d + mass E y d) * d.val) ≡ 0 [MOD 49]
  timed : Timed A B
  lower : Covers D E
  other : Covers E D

variable {G : Type u} [Group G] [Fintype G] {π : G →* Nine.Three}
  {a b : G → Fin 49} {p : Shape} {ε : Bool}

theorem Oriented.diagram (h : Oriented a b p ε) (n : Fintype.card G = 27)
    (onto : Function.Surjective π) :
    Diagram (table π a) (table (view π ε) b) (table π (grade ∘ a))
      (table (view π ε) (grade ∘ b)) p := by
  have size (ρ : G →* Nine.Three) (surj : Function.Surjective ρ) :
      population ρ univ 1 = 9 := by
    have eq := card_quotient surj
    rw [Fintype.card_multiplicative, Fintype.card_fin] at eq
    omega
  have right := view_onto onto ε
  refine ⟨?_, ?_, ?_, h.weighted π, fun _ _ eq => h.clock_equal π eq, ?_, ?_⟩
  · rw [← size π onto]
    exact h.left.frame n onto
  · rw [← size _ right]
    exact h.right.frame n right
  · rw [← size π onto]
    exact h.project n onto
  · intro d ne i y
    exact (h.occupancy n onto ne i y.toAdd).1
  intro d ne i y
  rw [add_comm]
  exact (h.occupancy n onto ne i y.toAdd).2

end ConductorDescent.Interval.Digits
