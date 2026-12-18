module

public import ConductorDescent.Interval.NineProfiles
public import ConductorDescent.Interval.NineQuotients

/-!
# Reading a column from the three time fibres

Shift the target population by the chosen quotient lag.
Its scalar product with the source counts all products
above that lag.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G]

/-- The population triple beginning at the given shift. -/
@[expose]
noncomputable def table (π : G →* Three) (S : Finset G) (h : Fin 3) : Triple :=
  (population π S (Multiplicative.ofAdd 0 * Multiplicative.ofAdd h),
    population π S (Multiplicative.ofAdd 1 * Multiplicative.ofAdd h),
    population π S (Multiplicative.ofAdd 2 * Multiplicative.ofAdd h))

/-- The source in order and the target cyclically shifted. -/
@[expose]
noncomputable def read (π : G →* Three) (S T : Finset G) (h : Fin 3) : Triple :=
  column (table π S 0) (table π T h)

theorem three_sum {f : Three → ℕ} : ∑ i, f i = f 1 + f (.ofAdd 1) + f (.ofAdd 2) := by
  rw [← (Multiplicative.ofAdd : Fin 3 ≃ Three).sum_comp f, Fin.sum_univ_three]
  rfl

omit [Fintype G] in
theorem table_mem (π : G →* Three) {S : Finset G} (size : S.card = 7) :
    table π S 0 ∈ triples := by
  apply population_mem
  have h := sum_population π S
  rw [three_sum, size] at h
  exact h

theorem read_mass (π : G →* Three) (S T : Finset G) (h : Fin 3) :
    (∑ t with π t = Multiplicative.ofAdd h, cuts S T t) = (read π S T h).1 := by
  have eq := fibre_cuts π S T (Multiplicative.ofAdd h)
  rw [three_sum] at eq
  refine Eq.trans ?_ eq
  congr 2

omit [Fintype G] in
theorem read_profile (π : G →* Three) (S T : Finset G) :
    profile (table π S 0) (table π T 0) =
      (read π S T 0, read π S T 1, read π S T 2) := by
  rfl

theorem read_total (π : G →* Three) (S T : Finset G) :
    (read π S T 0).1 + (read π S T 1).1 + (read π S T 2).1 = S.card * T.card := by
  rw [← read_mass, ← read_mass, ← read_mass]
  have sum := sum_fiberwise univ π (cuts S T)
  rw [three_sum, cuts_sum] at sum
  exact sum

end ConductorDescent.Interval.Nine
