module

public import ConductorDescent.Interval.AssemblyConclusion
import ConductorDescent.Interval.AssemblyLower
import ConductorDescent.Interval.StrictOdd
import ConductorDescent.Interval.Order22Result
import ConductorDescent.Interval.LastExclusion

/-!
# The full strict interval at seven

Use the two-cycle theorem through thirteen, the odd-order
reduction thereafter, and the three even-order arguments.
The resulting inventory is the literal descent conclusion.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {k : ℕ}

theorem seven (hk : 1 < k) (ko : Odd k) (least : 7 = k.minFac)
    (n : 1 < Fintype.card G) (hi : Fintype.card G ≤ 26)
    (ft : FeitThompson G) (some : (legendrePairs k G).Nonempty) : Assembly.Result k 7 G := by
  by_cases lo : 14 ≤ Fintype.card G
  · rcases Nat.even_or_odd (Fintype.card G) with even | uneven
    · by_cases top : Fintype.card G ≤ 20
      · exact early ko least lo top even ft some
      by_cases next : Fintype.card G = 22
      · exact Order22.result ko least next ft some
      refine conclude ko least hi ft ?_ some
      intro A B pair sa sb
      rcases reduce ko least lo hi even pair sa sb with done | ⟨_, q, r, l, u⟩
      · exact done
      obtain ⟨i, eq⟩ := even
      exact (Last.impossible ko least (by omega) pair l u).elim
    exact odd ko least lo hi uneven ft some
  exact Assembly.lower hk ko least n (by omega) ft (.inr (by omega)) some

end ConductorDescent.Interval.Strict
