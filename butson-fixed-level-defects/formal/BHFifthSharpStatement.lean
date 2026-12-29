module

public import BHFifthStatement
public import BHP12OrdinaryPull
public import BHP12ExceptionalClock
public import ButsonQuinticPrinted

/-! Equivalence of the printed matrices, the strict gap off the exceptional class,
and a faithful restriction of the joint action to two branches. -/

public section

namespace Butson.Fifth

open Quintic DirectionLaw.Optimizer DirectionLaw.Optimizer.Monomial Filter
open scoped Topology

/-- The common input change is fixed by block zero. Normalization preserves both defects. -/
@[expose] def Normalization : Prop :=
  ∀ π : Profile, ∃ ν : Normalized, ∃ a : F → Fˣ, ∃ b : F → F,
    a 0 = 1 ∧ b 0 = 0 ∧
    (∀ i x, ν.val i x = (a i).val * π i ((π 0).symm x) + b i) ∧
    Ordinary (matrix π) (matrix ν.val) ∧ cyclic ν.val = cyclic π ∧
    R ν.val 1 = R π 1 ∧ S ν.val 1 = S π 1

/-- Equivalence includes arbitrary row and column phases of modulus one. -/
@[expose] def PhysicalClasses : Prop :=
  ∀ π : Profile,
    (cyclic π = 5 ↔ Ordinary (matrix plain) (matrix π)) ∧
    (cyclic π = 10 ↔ Ordinary (matrix J) (matrix π))

/-- Limiting absolute gaps of the exceptional seed and all remaining profiles. -/
@[expose] def RemainingDensity : Prop :=
  Tendsto (printedGap J) atTop (𝓝 (1 / 10 - 1 / 6635520)) ∧
  (1 / 40 : ℝ) < 1 / 10 - 1 / 6635520 ∧
  ∀ π : Profile, cyclic π ≠ 10 → ∃ x : ℝ,
    Tendsto (printedGap π) atTop (𝓝 x) ∧ 0 ≤ x ∧ x ≤ 1 / 40

open DirectionLaw.Exceptional.Words (Letter)
open DirectionLaw.Exceptional.Clock (oldSlot place)

/-- One of two intercepts, one of five clock locations and a nonzero frequency. -/
abbrev TestMode := Bool × DirectionLaw.Exceptional.F × Letter

/-- The physical mode includes the exceptional frequency correction at clock zero. -/
@[expose] def testAddress (x : TestMode) : Address :=
  oldSlot (place (if x.1 then 2 else 3) x.2.1 1 x.2.2.val)

/-- Restriction to the forty modes is a faithful action by permutations. -/
@[expose] def FortyModes : Prop :=
  Nat.card TestMode = 40 ∧ Function.Injective testAddress ∧
  (∀ g ∈ image J, ∃ σ : Equiv.Perm TestMode, ∀ x, g (testAddress x) = testAddress (σ x)) ∧
  (∀ f ∈ image J, ∀ g ∈ image J,
    (∀ x, f (testAddress x) = g (testAddress x)) → f = g) ∧
  joint J = 5 * 6 ^ 4 * 4 ^ 5 ∧ 5 * 6 ^ 4 * 4 ^ 5 = (6635520 : ℕ)

end Butson.Fifth
