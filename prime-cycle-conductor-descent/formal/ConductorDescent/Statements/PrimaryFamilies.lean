module

public import ConductorDescent.Statements.ComparisonMatrices
public import ConductorDescent.Statements.OnePrime

/-!
# A small alphabet in a family of solutions

The coordinates of the parameter vary independently on the unit circle.
There can be no free parameters, in which case the family is a single point.
-/

public section

namespace ConductorDescent

universe u

/-- A normalized pair with arbitrary entries on the unit circle.
The two corrections at each nonidentity lag make the sum zero. -/
@[expose]
def UnitSolution {G : Type u} [Group G] [Fintype G]
    (P : (G → ℂ) × (G → ℂ)) : Prop :=
  (∀ x, ‖P.1 x‖ = 1 ∧ ‖P.2 x‖ = 1) ∧ rowSum P.1 = -1 ∧ rowSum P.2 = -1 ∧
  ∀ t : G, t ≠ 1 → autocorrelation P.1 t + autocorrelation P.2 t + 1 + 1 = 0

/-- Multiply every entry of each row by a monomial in the parameters. -/
@[expose]
noncomputable def monomialPair {G : Type u} {s : ℕ} (P : (G → ℂ) × (G → ℂ))
    (A B : G → Fin s → ℤ) (z : Fin s → ℂ) : (G → ℂ) × (G → ℂ) :=
  (fun x => P.1 x * ∏ j, z j ^ A x j, fun x => P.2 x * ∏ j, z j ^ B x j)

/-- The pair `Q` occurs in a family of normalized pairs containing `P`
at the all-ones parameter. The unit parameters range independently. -/
@[expose]
def InUnitFamily {G : Type u} [Group G] [Fintype G]
    (P Q : (G → ℂ) × (G → ℂ)) : Prop :=
  ∃ (s : ℕ) (A B : G → Fin s → ℤ),
    let U := {z : Fin s → ℂ | ∀ j, ‖z j‖ = 1}
    let f := monomialPair P A B
    (∀ z ∈ U, UnitSolution (f z)) ∧ Set.InjOn f U ∧ Q ∈ f '' U

end ConductorDescent
