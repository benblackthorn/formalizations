module

public import ConductorDescent.Applications.CoverObstruction
public import ConductorDescent.Applications.MotionMass

/-!
# Counting the occupied heights

Each row contains six completed pentagons. Charge one
to each occupied height and one more to each height with
at least six physical sites.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Finset

/-- The physical heights taken by a row. -/
@[expose]
def levels (U : Heights) : Finset ℤ := univ.image U

/-- One extra pentagon is certainly needed above five sites. -/
@[expose]
def extra (U : Heights) (d : ℤ) : ℕ := if 5 < (sites U d).card then 1 else 0

variable {U : Heights} {A : CyclicTime 29 → ℂ}

theorem member {d : ℤ} : d ∈ levels U ↔ ∃ i, U i = d := by simp [levels]

private theorem as_filter (U : Heights) (d : ℤ) :
    (sites U d).card = (univ.filter fun i => U i = d).card := by
  rw [sites, card_filter, card_filter, ← Multiplicative.ofAdd.sum_comp
    (fun i => if U i = d then (1 : ℕ) else 0)]

private theorem charge (h : Partition 6 (completedRow A) (completed U))
    {d : ℤ} (hd : d ∈ levels U) :
    5 * (1 + extra U d) ≤ (sites U d).card + if d = 0 then 1 else 0 := by
  obtain ⟨i, hi⟩ := member.mp hd
  have hp : 0 < (sites U d).card :=
    card_pos.mpr ⟨i.toAdd, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hm := h.mass (fun x => if x = d then 1 else 0)
  rw [Fintype.sum_option] at hm
  change 5 ∣ (if 0 = d then 1 else 0) + ∑ i, if U i = d then 1 else 0 at hm
  have hs := as_filter U d
  rw [card_filter] at hs
  rw [← hs] at hm
  unfold extra
  split_ifs at hm ⊢ <;> omega

theorem available (h : Partition 6 (completedRow A) (completed U)) :
    (levels U).card + ∑ d ∈ levels U, extra U d ≤ 6 := by
  have hc := sum_le_sum (s := levels U) (fun _ hd => charge h hd)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_add_distrib,
    sum_ite_eq'] at hc
  simp_rw [as_filter] at hc
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem
    (fun i _ => member.mpr ⟨i, rfl⟩), card_univ,
    show Fintype.card (CyclicTime 29) = 29 from ZMod.card 29] at hc
  split at hc <;> omega

end ConductorDescent.HeightFactors
