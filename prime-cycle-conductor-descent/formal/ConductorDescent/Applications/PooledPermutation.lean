module

public import ConductorDescent.Applications.PooledShape
public import ConductorDescent.Applications.MarkedRows

/-!
# Recovering a prescribed six-slot list

When a list is full, the lower bounds already sum to six.
Equal fibre sizes then give an actual reindexing of the slots.
-/

public section

namespace ConductorDescent.Pooled

variable {u v : Word} {A : CyclicTime 29 → ℂ} {ζ : ℂ} {L : List ℕ}

private theorem six (u : Word) : ∑ i : Fin 25, number u i.val = 6 := by
  simp_rw [number_val]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private theorem reindex (h : ∀ i : Fin 25, number v i.val ≤ number u i.val) :
    ∃ e : Equiv.Perm (Fin 6), ∀ j, u (e j) = v j := by
  have he (i : Fin 25) : Fintype.card {j // v j = i} = Fintype.card {j // u j = i} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← number_val, ← number_val]
    exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun i _ => h i)).mp ((six v).trans (six u).symm) i (Finset.mem_univ _)
  let r (i : Fin 25) := Fintype.equivOfCardEq (he i)
  let e := ((Equiv.sigmaFiberEquiv v).symm.trans
    (Equiv.sigmaCongrRight r)).trans (Equiv.sigmaFiberEquiv u)
  exact ⟨e, fun j => (r (v j) ⟨j, rfl⟩).property⟩

private theorem change_list (ha : MarkedRow A 5 ζ u)
    (h : ∀ i : Fin 25, number v i.val ≤ number u i.val) :
    MarkedRow A 5 ζ v := by
  obtain ⟨e, he⟩ := reindex h
  obtain ⟨s, hs⟩ := ha
  let T : CycleSlots (completedRow A) 5 6 := {
    slot := fun i => e.symm (s.slot i)
    label := fun j => s.label (e j)
    unit := fun j => s.unit (e j)
    value := fun i => by rw [e.apply_symm_apply, s.value]
    five := fun j => by
      apply Eq.trans _ (s.five (e j))
      exact congrArg Finset.card (Finset.filter_congr (fun _ _ => e.symm_apply_eq))
  }
  exact ⟨T, fun j => (hs (e j)).trans (congrArg (SharpData.phase ζ) (he j))⟩

theorem Shape.full (h : Shape u L) (ha : MarkedRow A 5 ζ u)
    (hc : ∀ i : Fin 25, number v i.val = L.count i.val ∧ L.count i.val ≤ 2) :
    MarkedRow A 5 ζ v := by
  refine change_list ha fun i => ?_
  obtain ⟨he, hl⟩ := hc i
  obtain ⟨hm, hn⟩ := h i
  rw [← number_pos, ← List.count_pos_iff] at hm
  omega

theorem Shape.labels (h : Shape u L) (ha : MarkedRow A 5 ζ u) (hζ : IsPrimitiveRoot ζ 25)
    {S : Finset (Fin 25)} (hs : ∀ i : Fin 25, i ∈ S ↔ i.val ∈ L) :
    rowLabels 5 A = S.image (SharpData.phase ζ) := by
  rw [ha.labels hζ]
  congr 1
  ext i
  rw [hs, ← (h i).1]
  simp [digits, Finset.mem_image, Fin.ext_iff]

end ConductorDescent.Pooled
