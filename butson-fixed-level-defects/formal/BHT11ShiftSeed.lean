module

public import BHC5ClockPower
public import BHPrimeFiveFact


public import ButsonQuinticStatements
public import Mathlib.Algebra.Field.ZMod

public import BHC5FourierLetter
public import Mathlib.Data.Fintype.Prod

public section


attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/-! The order-ℓ² chart. One permutation per first column coordinate,
with the original second row coordinate carrying the linear term. -/
noncomputable section
open Butson.FourierLetter
namespace Butson.ShiftChart

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Two prime-field coordinates indexing one site of the order-ℓ² seed. -/
abbrev AxisAt := SheetMeasure.Partial.Sites

/-- Seed exponent combining a bilinear term, a permuted coordinate and a block offset. -/
@[expose] def exponent (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (i j : AxisAt ℓ) : ZMod ℓ :=
  i.2 * j.1 + π j.1 i.1 * j.2 + D i.1 j.1

/-- Prime-root block matrix for the given permutations and additive offsets. -/
@[expose] def seed (ξ : ℂ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) : Matrix (AxisAt ℓ) (AxisAt ℓ) ℂ :=
  Matrix.of fun i j => tone ξ (exponent π D i j)

theorem prime_order : Fintype.card (AxisAt ℓ) = ℓ^2 := by
  change Fintype.card (ZMod ℓ × ZMod ℓ) = ℓ^2
  rw [Fintype.card_prod, ZMod.card, sq]

theorem entries {ξ : ℂ} (hz : IsPrimitiveRoot ξ ℓ)
    (π : ZMod ℓ → Equiv.Perm (ZMod ℓ)) (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) :
    ∀ i j, seed ξ π D i j ^ ℓ = 1 := by
  intro i j
  rw [seed, Matrix.of_apply, tone, ← pow_mul, Nat.mul_comm _ ℓ, pow_mul,
    hz.pow_eq_one, one_pow]

export Butson.Quintic (F)

/-- Specialization of the physical chart to the order-25 examples. -/
abbrev Axis := AxisAt 5

theorem order : Fintype.card Axis = 25 := prime_order (ℓ := 5)

end Butson.ShiftChart
end
