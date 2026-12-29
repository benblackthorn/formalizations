module

public import BHRamificationStatement

import BHKarlssonBranches
import BHStraightSolution

public section

noncomputable section

namespace BHRamification

open BHWholeGerm (Seed Point Solution)
open BHPrintedPair.P8 (base positive)
open scoped ComplexConjugate

/-- The old column indices in the frame of the reconstruction. -/
@[expose] def back : Fin 6 → Fin 6 := ![3,4,0,1,5,2]

/-- Reverse the frame, using the old first column to restore the row phases. -/
@[expose] def unframe (H : Seed) : Seed :=
  fun i j => H (rows i) (back j) * conj (H (rows i) 3)

private theorem swap_rows : ∀ i, rows (rows i) = i := by decide

private theorem back_cols : ∀ j, back (cols j) = j := by decide

private theorem cols_back : ∀ j, cols (back j) = j := by decide

private def order : Equiv.Perm (Fin 6) := ⟨cols, back, back_cols, cols_back⟩

theorem unit_entry {H : Seed} (h : Solution H) (i j : Fin 6) :
    H i j * conj (H i j) = 1 := h.1.1 i j

private theorem moved {H : Seed} (h : Solution H) (c : Equiv.Perm (Fin 6)) :
    Solution (fun i j => H (rows i) (c j) * conj (H (rows i) (c 0))) := by
  let G : Seed := fun i j => H (rows i) (c j) * conj (H (rows i) (c 0))
  have unit (i j : Fin 6) : G i j * conj (G i j) = 1 := by
    unfold G
    rw [map_mul, starRingEnd_self_apply, mul_mul_mul_comm, unit_entry h,
      mul_comm (conj _), unit_entry h, one_mul]
  refine ⟨⟨unit,?_,?_⟩, fun _ => unit_entry h _ _, ?_⟩
  · intro i
    change (∑ j, G i j * conj (G i j)) = _
    simp [unit]
  · intro i k ne
    have diff : rows i ≠ rows k := Function.Injective.ne
      (Function.LeftInverse.injective (show Function.LeftInverse rows rows from swap_rows)) ne
    have sum : (∑ j, H (rows i) (c j) * conj (H (rows k) (c j))) = 0 :=
      (Equiv.sum_comp c (fun l => H (rows i) l * conj (H (rows k) l))).trans
        (h.1.2.2 _ _ diff)
    change (∑ j, G i j * conj (G k j)) = _
    calc
      _ = (∑ j, H (rows i) (c j) * conj (H (rows k) (c j))) *
          (conj (H (rows i) (c 0)) * H (rows k) (c 0)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        unfold G
        rw [map_mul, starRingEnd_self_apply, mul_mul_mul_comm]
      _ = 0 := by rw [sum, zero_mul]
  · intro j
    change H 0 (c j) * conj (H 0 (c 0)) = 1
    rw [h.2.2, h.2.2, map_one, one_mul]

theorem unframe_solution {H : Seed} (h : Solution H) : Solution (unframe H) :=
  moved h order.symm

theorem frame_unframe {H : Seed} (h : Solution H) : frame (unframe H) = H := by
  funext i j
  change H (rows (rows i)) (back (cols j)) * conj (H (rows (rows i)) 3) *
    conj (H (rows (rows i)) 0 * conj (H (rows (rows i)) 3)) = H i j
  rw [swap_rows, back_cols, h.2.1, one_mul, starRingEnd_self_apply, mul_assoc,
    mul_comm (conj _), unit_entry h, mul_one]

private theorem base_solution : Solution base := by
  have h := BHStraight.answer.2.2.2.1 0 0
  rw [show BHStraight.motion ((0 : ℝ) • BHStraight.speed) 0 = base from by
    ext i j : 1
    simp [BHStraight.motion]] at h
  refine ⟨h,?_,?_⟩
  · intro i
    fin_cases i <;> exact pow_zero (positive 8)
  · intro j
    fin_cases j <;> exact pow_zero (positive 8)

theorem seed_solution : Solution (frame base) := moved base_solution order

theorem unframe_seed : unframe (frame base) = base := by
  funext i j
  change base (rows (rows i)) (cols (back j)) * conj (base (rows (rows i)) 2) *
    conj (base (rows (rows i)) 0 * conj (base (rows (rows i)) 2)) = base i j
  rw [swap_rows, cols_back, base_solution.2.1, one_mul, starRingEnd_self_apply, mul_assoc,
    mul_comm (conj _), unit_entry base_solution, mul_one]

theorem analytic_unframe {F : Point → Seed} (h : AnalyticAt ℝ F 0) :
    AnalyticAt ℝ (fun v => unframe (F v)) 0 := by
  have entry (i j : Fin 6) := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h i) j
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  exact (entry _ _).mul (BHKarlsson.analytic_conj (entry _ _))

theorem analytic_frame_entry (i j : Fin 6) :
    AnalyticAt ℝ (fun H : Seed => frame H i j) base := by
  have h : AnalyticAt ℝ (fun H : Seed => H) base := analyticAt_id
  have entry (k l : Fin 6) := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h k) l
  exact (entry _ _).mul (BHKarlsson.analytic_conj (entry _ _))

end BHRamification
end
