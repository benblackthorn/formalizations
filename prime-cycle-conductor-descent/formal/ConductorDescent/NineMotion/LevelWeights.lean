module

public import ConductorDescent.Applications.CoverLevels

/-!
# Multiplicities on the completed rows

The physical sites of a level determine its number of pentagons,
including the pentagon of the correction at height zero. Each
occupied level uses a positive number of the six pentagons.
-/

public section

namespace ConductorDescent.NineMotion

open Motion HeightFactors Finset

/-- The weight of a level is its size after completion, divided by five. -/
@[expose]
def weight (U : Heights) (d : ℤ) : ℕ :=
  ((sites U d).card + if d = 0 then 1 else 0) / 5

variable {U : Heights} {A : CyclicTime 29 → ℂ} {d : ℤ}

theorem five_weight (h : Partition 6 (completedRow A) (completed U)) (d : ℤ) :
    5 * weight U d = (sites U d).card + if d = 0 then 1 else 0 := by
  apply Nat.mul_div_cancel'
  have hm := h.mass (fun x => if x = d then 1 else 0)
  rw [Fintype.sum_option] at hm
  change 5 ∣ (if 0 = d then 1 else 0) + ∑ i, if U i = d then 1 else 0 at hm
  rw [← Multiplicative.ofAdd.sum_comp, add_comm] at hm
  simpa only [sites, card_filter, eq_comm (a := 0) (b := d)] using hm

theorem weight_pos (h : Partition 6 (completedRow A) (completed U))
    (hd : d ∈ levels U) : 0 < weight U d := by
  obtain ⟨i, hi⟩ := member.mp hd
  have hp : 0 < (sites U d).card :=
    card_pos.mpr ⟨i.toAdd, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have := five_weight h d
  omega

theorem sum_weights (h : Partition 6 (completedRow A) (completed U)) (s : Finset ℤ) :
    5 * ∑ d ∈ s, weight U d =
      (univ.filter fun i : ZMod 29 => U (Multiplicative.ofAdd i) ∈ s).card +
        if 0 ∈ s then 1 else 0 := by
  rw [mul_sum]
  simp_rw [five_weight h, sites]
  rw [sum_add_distrib, sum_ite_eq', sum_card_fiberwise_eq_card_filter]

theorem six_weights (h : Partition 6 (completedRow A) (completed U))
    (hz : ∃ i, U i = 0) : ∑ d ∈ levels U, weight U d = 6 := by
  have hm := sum_weights h (levels U)
  rw [filter_true_of_mem (fun i _ => member.mpr ⟨Multiplicative.ofAdd i, rfl⟩),
    card_univ, ZMod.card, ite_eq_left (member.mpr hz)] at hm
  omega

theorem odd_weights (h : Partition 6 (completedRow A) (completed U)) :
    5 * ∑ d ∈ levels U with d % 2 = 1, weight U d = (oddSites U).card := by
  rw [sum_weights h]
  have hm (i : ZMod 29) : U (Multiplicative.ofAdd i) ∈ levels U :=
    member.mpr ⟨_, rfl⟩
  simp only [mem_filter, hm, true_and, Int.zero_emod, zero_ne_one, and_false,
    ite_false, add_zero, oddSites]

end ConductorDescent.NineMotion
