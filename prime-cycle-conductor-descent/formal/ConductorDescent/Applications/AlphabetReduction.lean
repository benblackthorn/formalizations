module

public import Mathlib.Data.Nat.Prime.Defs
public import ConductorDescent.Statements.CyclicPairs
import ConductorDescent.Boundary.Roots

/-!
# Row lengths and the enlarged alphabet

Counting the added occurrence gives the capacities at the three lengths. Enlarging
an odd alphabet of order prime to three by a factor of five preserves every pair.
-/

public section

namespace ConductorDescent

/-- The completed rows have twenty, twenty-five and thirty occurrences. -/
theorem completed_row_sizes :
  Fintype.card (Option (CyclicTime 19)) = 4 * 5 ∧
  Fintype.card (Option (CyclicTime 24)) = 5 * 5 ∧
  Fintype.card (Option (CyclicTime 29)) = 6 * 5 := by
  simp [CyclicTime, ZMod.card]

/-- Enlarging the alphabet leaves both rows and all the lag equations unchanged. -/
theorem legendrePairs_subset_of_dvd {G : Type*} [Group G] [Fintype G]
    {k m : ℕ} (h : k ∣ m) : legendrePairs k G ⊆ legendrePairs m G := by
  rintro P ⟨hA, hB, hc⟩
  exact ⟨fun x => Boundary.letter_of_dvd h (hA x),
    fun x => Boundary.letter_of_dvd h (hB x), hc⟩

/-- The enlarged alphabet has least prime factor five and includes every original pair. -/
theorem fivefold_reduction :
  ∀ k : ℕ, 0 < k → Odd k → ¬ (3 ∣ k) →
    (5 * k).minFac = 5 ∧ roots k ⊆ roots (5 * k) ∧
    legendrePairs k (CyclicTime 19) ⊆ legendrePairs (5 * k) (CyclicTime 19) := by
  intro k hk ho ht
  have hd : k ∣ 5 * k := dvd_mul_left _ _
  refine ⟨?_, fun _ hz => Boundary.letter_of_dvd hd hz, legendrePairs_subset_of_dvd hd⟩
  have large : 1 < 5 := by decide
  have hp := Nat.minFac_prime (large.trans_le (Nat.le_mul_of_pos_right 5 hk)).ne'
  have hl := Nat.minFac_le_of_dvd large (dvd_mul_right 5 k)
  have hn : (5 * k).minFac ≠ 2 := by
    intro he
    obtain ⟨j, hj⟩ := ho
    have h2 := Nat.minFac_dvd (5 * k)
    rw [he] at h2
    omega
  have hn' : (5 * k).minFac ≠ 3 := by
    intro he
    have h3 := Nat.minFac_dvd (5 * k)
    rw [he] at h3
    omega
  have h4 : (5 * k).minFac ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
  have := hp.two_le
  omega

end ConductorDescent
