module

public import ConductorDescent.Applications.PooledShape
public import ConductorDescent.Applications.MarkedRows
import ConductorDescent.Boundary.Roots

/-!
# Reversing one row and conjugating it

Time inversion and conjugation together preserve every individual
autocorrelation. They negate the slot digits in the chosen generator.
-/

public section

namespace ConductorDescent.Pooled

/-- Adjoint of a cyclic row. -/
@[expose]
noncomputable def adjoint (A : CyclicTime 29 → ℂ) (i : CyclicTime 29) : ℂ := star (A i⁻¹)

/-- Changes of row preserving the alphabet and all equations. -/
structure Equivalent (A A' : CyclicTime 29 → ℂ) : Prop where
  letter : IsRow 125 A → IsRow 125 A'
  sum : rowSum A = -1 → rowSum A' = -1
  lag : ∀ t, autocorrelation A' t = autocorrelation A t

variable {A : CyclicTime 29 → ℂ} {ζ : ℂ} {u : Word}

theorem equivalent_adjoint (A : CyclicTime 29 → ℂ) : Equivalent A (adjoint A) := by
  refine ⟨fun h i => ?_, fun h => ?_, fun t => ?_⟩
  · change star (A i⁻¹) ^ 125 = 1
    rw [← star_pow, show A i⁻¹ ^ 125 = 1 from h i⁻¹, star_one]
  · have he : rowSum (adjoint A) = star (rowSum A) := by
      rw [rowSum, rowSum, star_sum, ← Equiv.sum_comp (Equiv.inv (CyclicTime 29))
        (fun i => star (A i))]
      rfl
    rw [he, h, star_neg, star_one]
  let e := (Equiv.mulRight t).trans (Equiv.inv (CyclicTime 29))
  rw [autocorrelation, autocorrelation, ← e.sum_comp (fun i => A i * star (A (i * t)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change star (A i⁻¹) * star (star (A (i * t)⁻¹)) =
    A (i * t)⁻¹ * star (A ((i * t)⁻¹ * t))
  rw [star_star, mul_inv, mul_assoc, inv_mul_cancel, mul_one, mul_comm]

theorem marked_adjoint (h : MarkedRow A 5 ζ u) (hζ : IsPrimitiveRoot ζ 25) :
    MarkedRow (adjoint A) 5 ζ (opposite u) := by
  obtain ⟨s, hs⟩ := h
  let e := Equiv.optionCongr (Equiv.inv (CyclicTime 29))
  have he (i) : completedRow (adjoint A) i = star (completedRow A (e i)) := by
    cases i with
    | none => exact (star_one _).symm
    | some => rfl
  let T : CycleSlots (completedRow (adjoint A)) 5 6 := {
    slot := fun i => s.slot (e i)
    label := fun j => star (s.label j)
    unit := fun j => by rw [norm_star, s.unit]
    value := fun i => by rw [he, ← star_pow, s.value]
    five := fun j => by
      rw [Finset.card_filter, e.sum_comp (fun i => if s.slot i = j then 1 else 0),
        ← Finset.card_filter, s.five]
  }
  refine ⟨T, fun j => ?_⟩
  change star (s.label j) = SharpData.phase ζ (-u j)
  rw [hs, SharpData.phase_neg hζ]
  exact Boundary.star_eq_inv (by decide : (25 : ℕ) ≠ 0) (Boundary.letter_pow hζ.pow_eq_one)

end ConductorDescent.Pooled
