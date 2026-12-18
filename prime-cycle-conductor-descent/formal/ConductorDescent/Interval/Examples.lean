module

public import ConductorDescent.Examples
import ConductorDescent.Interval.Cyclic
public import ConductorDescent.Interval.Normalization
public import ConductorDescent.Interval.Primary

/-!
# Projection, phases and cyclic moves at alphabet order fifteen

Use the normalized order-five pair from the paper. Its entries are cube roots.
The first phased row illustrates the adjoint law at additive lag one.
-/

public section

namespace ConductorDescent.Examples

open Boundary

/-- Transport the cycle of cube roots rotated by a primitive fifth root. -/
theorem project_at_fifteen :
    SplitsIntoCycles 1 3 (fun z : ↥(roots 3) => primaryProjection 15 3 (root 5 * z.val)) := by
  let W : ↥(roots 3) → ℂ := fun z => root 5 * z.val
  have h := root_primitive 5 (by decide)
  have row : IsRow 15 W :=
    phase_row (root 5) (letter_of_dvd (by decide : 5 ∣ 15) h.pow_eq_one)
      (fun z : ↥(roots 3) => z.val) (fun z => letter_of_dvd (by decide : 3 ∣ 15) z.2)
  have split : SplitsIntoCycles 1 3 W :=
    ⟨fun _ => root 5, fun _ => Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one (by decide),
      Equiv.uniqueProd _ (Fin 1), fun _ _ => rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, transport⟩ :=
    projection_preserves_cycles.{0} 15 3 (by decide) (by decide) (by decide)
  exact transport _ 1 W row split

/-- Squaring every fifteenth root is a single field action. -/
theorem square_at_fifteen :
    let K := Subfield.closure (roots 15)
    ∃ σ : K ≃+* K, σ (-1) = -1 ∧ σ (-2) = -2 ∧
      (∀ z : K, (z : ℂ) ∈ roots 15 → (σ z : ℂ) = (z : ℂ) ^ 2) :=
  alphabet_powers 15 2 (by decide) (by decide)

/-- At additive lag one on the first phased row the adjoint keeps the same lag. -/
theorem adjoint_at_five :
    let t := Multiplicative.ofAdd (1 : ZMod 5)
    autocorrelation (fun x => star (first x⁻¹)) t = autocorrelation first t :=
  (cyclic_lags 15 5 (by decide) (by decide) first order_five_at_root.1.1
    (Multiplicative.ofAdd (1 : ZMod 5))).1

/-- There are 225 ordered lifts by phases. Squaring both rows preserves normalization. -/
theorem fibre_and_power_at_five :
    let A := fiveRow (root 15 ^ 5) OrderFive.firstExponents
    let B := fiveRow (root 15 ^ 5) OrderFive.secondExponents
    (normalizationFibre 15 (A, B)).encard = 225 ∧
      (fun x => A x ^ 2, fun x => B x ^ 2) ∈ normalizedPairs 15 (CyclicTime 5) := by
  intro A B
  have h : (A, B) ∈ normalizedPairs 15 (CyclicTime 5) := by
    rw [boundary_at_five.2.2.1]
    exact (order_five_example (root 15) (root_primitive 15 (by decide))).1
  refine ⟨?_, cyclic_operations 15 5 (by decide) (by decide) (A, B) h _
    (Or.inr (Or.inr (Or.inl ⟨2, by decide, rfl⟩)))⟩
  rw [normalization_fibres 15 (CyclicTime 5) (by decide)
    (by rw [Fintype.card_multiplicative, ZMod.card]; decide) _ h]
  norm_num

end ConductorDescent.Examples
