module

public import ConductorDescent.Interval.DigitsOriented
import ConductorDescent.Interval.DigitsQuotient

/-!
# Transporting a reversed lag to a quotient

Only the abelian quotient is inverted. No inversion map
on the original group is treated as a homomorphism.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] {H : Type v} [CommGroup H]
  {π : G →* H} {ε : Bool}

/-- Projection appropriate to the chosen lag convention. -/
@[expose]
def view (π : G →* H) (ε : Bool) : G →* H := if ε then π⁻¹ else π

theorem view_turn (π : G →* H) (ε : Bool) (x : G) :
    view π ε (turn ε x) = π x := by cases ε <;> simp [turn, view]

theorem view_onto (onto : Function.Surjective π) (ε : Bool) :
    Function.Surjective (view π ε) := by
  intro y
  obtain ⟨x, rfl⟩ := onto y
  exact ⟨turn ε x, view_turn _ _ _⟩

variable [Fintype G] {a b : G → Fin 49} {p : Shape}

omit [Group G] [Fintype G] in
theorem signed_grade (ε : Bool) (a : G → Fin 49) :
    grade ∘ signed ε a = signed ε (grade ∘ a) := by
  ext x
  cases ε <;> simp [signed, grade_neg]

variable [Fintype H]

theorem signed_mass {E : Type} [AddCommGroup E] [Fintype E] [DecidableEq E]
    (π : G →* H) (ε : Bool) (a : G → E) (h : H) (d : E) :
    mass (table π (signed ε a)) h d = mass (table (view π ε) a) h d := by
  rw [← fibre_mass, ← fibre_mass]
  refine sum_equiv (turn ε) (fun x => ?_) (fun x _ => signed_column a ε x d)
  simp [view_turn]

theorem Oriented.project (h : Oriented a b p ε) (n : Fintype.card G = 27)
    (onto : Function.Surjective π) :
    ∃ m : H → Fin 7 → ℕ,
      Projected (population π univ 1) (table π a) (table (view π ε) b)
        (fun y j => m y (grade j)) ∧
      Projected (population π univ 1) (table π (grade ∘ a)) (table (view π ε) (grade ∘ b))
        (fun y d => m y d * 7) := by
  obtain ⟨m, l, r⟩ := h.original.projected n onto
  refine ⟨m, fun y j => ?_, fun y d => ?_⟩
  · simpa only [signed_mass] using l y j
  simpa only [signed_grade, signed_mass] using r y d

theorem Oriented.weighted (h : Oriented a b p ε) (π : G →* H) (y : H) :
    (∑ d, (mass (table π (grade ∘ a)) y d + mass (table (view π ε) (grade ∘ b)) y d)
      * d.val) ≡ 0 [MOD 49] := by
  simpa only [signed_grade, signed_mass] using h.original.weighted_mass π y

end ConductorDescent.Interval.Digits
