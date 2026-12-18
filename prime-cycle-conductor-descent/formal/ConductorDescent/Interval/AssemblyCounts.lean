module

public import ConductorDescent.Interval.AssemblyConclusion
import ConductorDescent.Interval.CountPairs
import ConductorDescent.Interval.PrimePowers

/-!
# Counting after descent at a fixed alphabet

The count for the prime alphabet is unconditional. Use the fixed
descent conclusion only on witnesses, so the formulas also hold
when no pair exists.
-/

public section

namespace ConductorDescent.Interval.Assembly

universe u v

open Boundary Finset
open scoped Classical

variable {k p r : ℕ} {G : Type u} [Group G] [Fintype G]

theorem counts (ko : Odd k) (n : 1 < Fintype.card G)
    (rp : r.Prime) (rd : r ∣ k) (rh : r ∣ Fintype.card G + 1)
    (result : (legendrePairs k G).Nonempty → Result k p G) :
    legendrePairs r G ⊆ legendrePairs k G ∧
    ((legendrePairs k G).Nonempty ↔ (legendrePairs r G).Nonempty) ∧
    (legendrePairs k G).encard = ↑(k ^ 2) * (normalizedPairs k G).encard ∧
    (normalizedPairs k G = normalizedPairs r G →
      (legendrePairs k G).encard = ↑((k / r) ^ 2) * (legendrePairs r G).encard) := by
  have incl : legendrePairs r G ⊆ legendrePairs k G := pairs_mono rd
  have big : (legendrePairs k G).encard = ↑(k ^ 2) * (normalizedPairs k G).encard := by
    apply count_pairs ko.pos n
    rintro ⟨A, B⟩ pair
    obtain ⟨_, _, _, _, _, _, _, _, norm, _⟩ := result ⟨_, pair⟩
    obtain ⟨a, b, ha, hb, member, _⟩ := norm A B pair
    exact ⟨a, ha.1, b, hb.1, member⟩
  have small := prime_power_count (G := G) rp.one_lt (ko.of_dvd_nat rd) rp.minFac_eq.symm
    ⟨1, (pow_one _).symm⟩ n
  refine ⟨incl, ⟨?_, fun h => h.mono incl⟩, big, count_transfer rd big small⟩
  intro ex
  obtain ⟨s, _, _, _, only, _, _, _, _, hit, _⟩ := result ex
  rw [only r rp rd rh]
  exact hit

end ConductorDescent.Interval.Assembly
