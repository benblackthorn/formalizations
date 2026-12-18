module

public import ConductorDescent.SmallNorm.TernaryTwice
import ConductorDescent.SmallNorm.TernaryVerified
import ConductorDescent.SmallNorm.TernaryComplete
import ConductorDescent.SmallNorm.TernarySparse
import ConductorDescent.SmallNorm.TernaryDense

/-!
# Signed descent at order eleven

The exterior comparisons leave only the first template. Use this
conclusion for the seventh powers and then for the original rows.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {k : ℕ}

theorem reduction (ho : Odd k) : Reduction k G := by
  intro A B a b u c d
  obtain ⟨vc, vd⟩ := Screen.retain_pair screen_verified u c d ho.pos.ne' a b
  rcases alternatives ho a b u c d (Item.valid vc) (Item.valid vd) with h | ⟨p, q⟩
  · exact h
  exact (DenseCases.exclude_dense ho a b u c d vc vd p q).elim

theorem signed_eleven (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) (left : rowSum A = -1 ∨ rowSum A = 1)
    (right : rowSum B = -1 ∨ rowSum B = 1) (split : Separated A B) :
    (A, B) ∈ normalizedPairs 3 G :=
  twice ho least size pair left right split (reduction ho)

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
