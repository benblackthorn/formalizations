module

public import ConductorDescent.Statements.FreeCoordinates
public import Mathlib.Algebra.Group.TypeTags.Finite
import ConductorDescent.Support.Monomials
import ConductorDescent.Support.RecordSplittings
import ConductorDescent.OrderFive.Pair
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.PrimeCounts
import ConductorDescent.Boundary.Roots

/-!
# Two ternary cycles per row

The rank refers to a chosen set of partitions. The assertion includes
the possibility of rank zero.
-/

public section

namespace ConductorDescent.Examples

open Boundary ConductorDescent.Interval Slot

theorem ternary_slots :
    ∃ (P : OrderedRows (Multiplicative (ZMod 5))) (C : Book (Multiplicative (ZMod 5)) 2)
      (L : LagBook (Multiplicative (ZMod 5)) 2) (s : ℕ) (X : (Fin s → Values 2 ℤ)),
      Recorded 3 3 P C ∧ RecordedLags 3 P L ∧ FreeBasis C L X ∧
      Set.InjOn (vary C P X) {z | ∀ i, ‖z i‖ = 1} ∧ UnitSolution P := by
  let ω := root 15 ^ 5
  let P : OrderedRows (CyclicTime 5) :=
    (fiveRow ω ![0, 1, 2, 2, 1], fiveRow ω ![0, 2, 1, 1, 2])
  have pair : P ∈ normalizedPairs 3 (CyclicTime 5) :=
    (order_five_example (root 15) (root_primitive 15 (by decide))).1
  have size : Fintype.card (CyclicTime 5) = 5 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have count : Fintype.card (CyclicTime 5) + 1 = 2 * 3 := by rw [size]
  have cycles {W : CyclicTime 5 → ℂ} (letters : IsRow 3 W) (sum : rowSum W = -1) :
      SplitsIntoCycles 2 3 (completedRow W) := by
    obtain ⟨a, z⟩ := completed_zero letters sum
    exact prime_cycles Nat.prime_three a z (Fintype.card_option.trans count)
  obtain ⟨C, L, R, T⟩ := record (P := P) pair.1.1 pair.1.2.1
    (cycles pair.1.1 pair.2.1) (cycles pair.1.2.1 pair.2.2)
    (prime_lag_cycles Nat.prime_three count pair.1)
  obtain ⟨⟨s, X, B⟩, all⟩ := free_parameters 3 3 2 (CyclicTime 5) (by decide) ⟨1, rfl⟩
    Nat.prime_three (dvd_refl _) (by omega) count P C L R T
  obtain ⟨eq, inj, sol, _⟩ := all s X B
  refine ⟨P, C, L, s, X, R, T, B, inj, ?_⟩
  rw [← eq]
  exact sol (fun _ => 1) fun _ => norm_one

end ConductorDescent.Examples
