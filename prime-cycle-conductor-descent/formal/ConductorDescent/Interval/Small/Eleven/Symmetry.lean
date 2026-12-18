module

import ConductorDescent.Interval.Small.Eleven.Separate
public import ConductorDescent.SmallNorm.TernarySeparation
import ConductorDescent.Applications.ProjectedEnergy

/-!
# Separating corrected lag sums by 105th powers at order eleven
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
open SmallNorm.Time.Eleven.Ternary
variable {n : ℕ}


theorem separated (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 11) (pair : (A,B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1) :
    Separated A B := by
  intro t ne z
  apply isolate
  intro j
  have cop : (1 + 105*j).Coprime 105 := by
    rw [Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left _
  have lag := (power_pair ho least size pair sa sb cop).2.2 t ne
  rw [powered_lag]
  exact (eq_neg_iff_add_eq_zero.mp lag)

end ConductorDescent.Interval.Small.ElevenSites
