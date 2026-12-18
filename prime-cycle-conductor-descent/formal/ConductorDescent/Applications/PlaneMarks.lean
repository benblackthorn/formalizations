module

public import ConductorDescent.Applications.PlaneAssignment
public import ConductorDescent.Applications.PlaneValues
import ConductorDescent.Applications.PlaneRead

/-!
# Restoring the marked sign

The signs at all physical sites of a row sum to zero. Thus the
five-valued sign at the mark is the negative of the sum at all
other occupied positions. Both the simultaneous arithmetic and
the scalar energy calculation use this same value.
-/

public section

namespace ConductorDescent.Plane

open SharpData

variable {u v : Fin 5 → Fin 25} {x : ℕ → ℕ} {t s r i : ℕ} {f g : Fin 25 → Fin 5}

theorem row_subset (u v : Fin 5 → Fin 25) (r : ℕ) :
    support (row u v r) ⊆ support u ∪ support v := by
  unfold row
  split
  · exact Finset.subset_union_left
  exact Finset.subset_union_right

private theorem neg_residue (a : ZMod 5) : (-a).val = (5 - a.val) % 5 := by
  revert a
  decide

private theorem erase_sum (h : Assignment u v x t f g s) (hr : r < 2) :
    ∑ i ∈ (Finset.range 9).erase 0, sign f g r (point x i) = -sign f g r 0 := by
  have he : (∑ i ∈ Finset.range 9, sign f g r (point x i)) = 0 := by
    rw [h.indexed (sign f g r) (fun d hd => h.absent r hr d
      (fun hm => hd (row_subset u v r hm)))]
    rw [← Finset.sum_subset (Finset.subset_univ (support (row u v r)))
      (fun d _ => h.absent r hr d), h.sum r hr]
  rw [← Finset.sum_erase_add _ _ (show 0 ∈ Finset.range 9 by decide), h.mark] at he
  exact add_eq_zero_iff_eq_neg.mp he

private theorem positions_sum (h : Assignment u v x t f g s) (hr : r < 2) :
    ∑ i ∈ (occupied t r).toFinset, sign f g r (point x i) = -sign f g r 0 := by
  rw [← erase_sum h hr]
  apply Finset.sum_subset
  · intro i hi
    obtain ⟨hl, hn, _⟩ := (show i < 9 ∧ i ≠ 0 ∧ number t r i ≠ 0 by
      simpa [occupied] using hi)
    exact Finset.mem_erase.mpr ⟨hn, Finset.mem_range.mpr hl⟩
  intro i hi hn
  obtain ⟨hz, hm⟩ := Finset.mem_erase.mp hi
  have hl := Finset.mem_range.mp hm
  apply h.absent r hr
  rw [← h.hit hr hl]
  intro hp
  exact hn (by simp [occupied, hl, hz, Nat.ne_of_gt hp])

theorem Assignment.value (h : Assignment u v x t f g s) (hr : r < 2) (hi : i < 9) :
    HasValue s (value t r i) (sign f g r (point x i)) := by
  by_cases hz : i = 0
  · subst i
    have hv : HasValue s (total (ordinary t r) (occupied t r))
        (∑ i ∈ (occupied t r).toFinset, sign f g r (point x i)) := by
      refine total_value h.smallSign (List.nodup_range.filter _) (fun j hj => ?_)
      obtain ⟨hl, hn, _⟩ := (show j < 9 ∧ j ≠ 0 ∧ number t r j ≠ 0 by
        simpa [occupied] using hj)
      exact ordinary_value h.smallSign t r j (h.raw r hr j hl hn)
    rw [positions_sum h hr, HasValue, neg_residue] at hv
    rw [Plane.value, ite_eq_left rfl, h.mark]
    exact hv
  rw [Plane.value, ite_eq_right hz]
  exact ordinary_value h.smallSign t r i (h.raw r hr i hi hz)

private theorem scalar_sum (h : Assignment u v x t f g s) (hr : r < 2) :
    (addUp (readSign t s r) 9 : ZMod 5) = -sign f g r 0 := by
  rw [addUp_eq, Nat.cast_sum, ← Finset.sum_erase_add _ _ (show 0 ∈ Finset.range 9 by decide),
    show readSign t s r 0 = 0 from rfl, Nat.cast_zero, add_zero, ← erase_sum h hr]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hz, hm⟩ := Finset.mem_erase.mp hi
  rw [readSign, ite_eq_right hz, h.raw r hr _ (Finset.mem_range.mp hm) hz, ZMod.natCast_zmod_val]

theorem Assignment.read (h : Assignment u v x t f g s) (hr : r < 2) (hi : i < 9) :
    readAll t s r i = (sign f g r (point x i)).val := by
  by_cases hz : i = 0
  · subst i
    rw [readAll, ite_eq_left rfl, h.mark, ← ZMod.val_natCast 5 (addUp (readSign t s r) 9),
      ← neg_residue, scalar_sum h hr, neg_neg]
  rw [readAll, ite_eq_right hz, readSign, ite_eq_right hz, h.raw r hr i hi hz]

end ConductorDescent.Plane
