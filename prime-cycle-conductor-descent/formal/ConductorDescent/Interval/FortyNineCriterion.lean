module

public import ConductorDescent.Interval.AssemblyConclusion
import ConductorDescent.Interval.AssemblyBuild
import ConductorDescent.Interval.Counting
import ConductorDescent.Interval.FortyNineReduction
import ConductorDescent.Interval.TimeNormalize
import ConductorDescent.Interval.TimeCycles

/-!
# A single alphabet test for the last endpoint

For a fixed group of order twenty-seven, the entire descent
conclusion for every alphabet with least prime seven is
equivalent to equality of the two normalized sets at alphabet
orders seven and forty-nine.
-/

public section

namespace ConductorDescent.Interval.FortyNine

universe u

variable {G : Type u} [Group G] [Fintype G]

theorem criterion (n : Fintype.card G = 27) :
    (∀ k : ℕ, Odd k → 7 = k.minFac → (legendrePairs k G).Nonempty →
      Assembly.Result k 7 G) ↔ normalizedPairs 49 G = normalizedPairs 7 G := by
  constructor
  · intro all
    refine Set.Subset.antisymm ?_ (normalized_mono (by decide : 7 ∣ 49))
    intro P pair
    have least : 7 = Nat.minFac 49 :=
      ((by decide : Nat.Prime 7).pow_minFac (by decide : 2 ≠ 0)).symm
    obtain ⟨r, _, _, _, unique, _, _, _, _, _, same⟩ :=
      all 49 ⟨24, by decide⟩ least ⟨P, pair.1⟩
    have eq : 7 = r := unique 7 (by decide) (by decide) (by rw [n]; decide)
    subst r
    exact (same (by simp)) ▸ pair
  intro eq k ko least some
  refine Assembly.build ko least (by omega) (Time.normalizes ko least n) ?_ some
  rintro ⟨W, V⟩ pair
  have small : (W, V) ∈ normalizedPairs 7 G := by
    by_contra outside
    obtain ⟨Q, h, bad⟩ := reduction ko least n pair outside
    exact bad (eq ▸ h)
  exact ⟨7, 4, by decide, least ▸ Nat.minFac_dvd k,
    Time.cycles ko least n pair, ⟨_, small.1⟩, fun _ => small⟩

end ConductorDescent.Interval.FortyNine
