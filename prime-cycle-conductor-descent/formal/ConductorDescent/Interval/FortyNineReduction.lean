module

public import ConductorDescent.Interval.FortyNineComparisons
import ConductorDescent.Interval.FortyNineDisplacement
import ConductorDescent.Interval.FortyNineLags
import ConductorDescent.Interval.TimeCycles

/-!
# Moving a counterexample into a fixed alphabet

Take a normalized pair at order twenty-seven over an alphabet whose
order has least prime divisor seven. If it has a letter outside the
seventh roots, the integral comparison system yields a normalized pair
over the forty-ninth roots that still has such a letter.
-/

public section

namespace ConductorDescent.Interval.FortyNine

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {W V : G → ℂ}

theorem reduction (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    (pair : (W, V) ∈ normalizedPairs k G) (outside : (W, V) ∉ normalizedPairs 7 G) :
    ∃ Q ∈ normalizedPairs 49 G, Q ∉ normalizedPairs 7 G := by
  have parts := Time.cycles ko least n pair
  obtain ⟨A⟩ := Labels.mark (j := 3) ko.pos.ne' (by decide : 7 ≠ 0) pair.1.1 parts.1
  obtain ⟨B⟩ := Labels.mark (j := 3) ko.pos.ne' (by decide : 7 ≠ 0) pair.1.2.1 parts.2.1
  have active : ∃ i, Motion.pair A.code B.code i ≠ 0 := by
    by_contra! none
    exact outside ⟨⟨A.over_prime (fun i => none (.inl i)),
      B.over_prime (fun i => none (.inr i)), pair.1.2.2⟩, pair.2⟩
  have sol := comparisons A B least n pair.1.1 pair.1.2.1 parts.2.2 active
  have dv : 7 ∣ k := least ▸ Nat.minFac_dvd k
  obtain ⟨u, fit, pow, i, ne⟩ := displacement ko.pos.ne' dv sol active
  refine ⟨_, normalized A B u pair.1.1 pair.1.2.1 parts.2.2 fit pow, fun small => ne ?_⟩
  rcases i with i | i
  · exact detect A _ small.1.1 i
  exact detect B _ small.1.2.1 i

end ConductorDescent.Interval.FortyNine
