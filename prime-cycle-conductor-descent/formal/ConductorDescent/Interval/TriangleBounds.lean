module

public import ConductorDescent.Interval.TriangleDescent
import ConductorDescent.Interval.TriangleSplit
import ConductorDescent.Interval.TriangleCombined
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.Counting

/-!
# Normalized pairs at order eight over odd multiples of three

The corrected lists at nonidentity lags split even when three, five
and seven all divide the alphabet order. The internal product count
gives balance. On the cyclic group the directed edge test then forces
all entries into the fifteenth roots.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

variable {k : ℕ}

theorem balanced_eight {G : Type*} [Group G] [Fintype G] (ko : Odd k) (dv : 3 ∣ k)
    (n : Fintype.card G = 8) {P : (G → ℂ) × (G → ℂ)} (hp : P ∈ normalizedPairs k G) :
    ∀ t, t ≠ 1 → Balanced (rowBag (correctedList P.1 P.2 t)) := by
  apply all_balanced ko dv n hp
  intro t ne
  have van := corrected_zero hp.1 ne
  have row := corrected_row (P := P) hp.1.1 hp.1.2.1 t
  have size := corrected_length P.1 P.2 t
  rw [n] at size
  have repeated : ¬ (rowBag (correctedList P.1 P.2 t)).Nodup := by
    intro nd
    have twice := Multiset.nodup_iff_count_le_one.mp nd 1
    rw [lag_count, ite_eq_left rfl] at twice
    omega
  by_cases seven : 7 ∣ k
  · obtain ⟨S, bound, sub⟩ := restricted_support ko dv n hp
    refine split_supported ko dv (fun _ => ⟨S, bound, 1, one_ne_zero, ?_⟩)
      (letters_rowBag _ row) van size.le (fun _ => repeated)
    simpa only [one_mul] using sub t
  exact split ko dv seven (letters_rowBag _ row) van size.le (fun _ => repeated)

/-- Normalized pairs on the cyclic group of order eight use only fifteenth
roots when the alphabet order is an odd multiple of three. -/
theorem bound_eight (ko : Odd k) (dv : 3 ∣ k) :
    normalizedPairs k (CyclicTime 8) ⊆ normalizedPairs 15 (CyclicTime 8) := by
  intro P hp
  have n : Fintype.card (CyclicTime 8) = 8 := by simp [Fintype.card_multiplicative, ZMod.card]
  exact from_balanced ko dv hp (balanced_eight ko dv n hp)

/-- Exact equality with the ternary set when five is absent. -/
theorem ternary_without_five (ko : Odd k) (dv : 3 ∣ k) (none5 : ¬ 5 ∣ k) :
    normalizedPairs k (CyclicTime 8) = normalizedPairs 3 (CyclicTime 8) := by
  refine Set.Subset.antisymm ?_ (normalized_mono dv)
  have small {z : ℂ} (hz : z ∈ roots k) (h : z ∈ roots 15) : z ∈ roots 3 := by
    have cop := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr none5
    exact coprime_roots cop (z := z ^ 3) ((pow_mul z 3 5).symm.trans h) (letter_pow hz)
  intro P hp
  have low := bound_eight ko dv hp
  exact ⟨⟨fun i => small (hp.1.1 i) (low.1.1 i),
    fun i => small (hp.1.2.1 i) (low.1.2.1 i), hp.1.2.2⟩, hp.2⟩

end ConductorDescent.Interval.Triangles
