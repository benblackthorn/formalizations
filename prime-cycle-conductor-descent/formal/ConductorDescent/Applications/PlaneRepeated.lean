module

public import ConductorDescent.Applications.PlaneRead

/-!
# Correctness of the isolated-edge rejection

An edge flagged by the mask has one realization in just one
row. Absence of every competing occupied edge in its bin makes
this a singleton directed difference in the original slot lists.
-/

public section

namespace ConductorDescent.Plane

open SharpData

private theorem one_slot {w : Fin 5 → Fin 25} {d a b : Fin 25}
    (he : a - b = d) (ha : count w a = 1) (hb : count w b = 1)
    (hu : ∀ x ∈ support w, ∀ y ∈ support w, x - y = d → x = a ∧ y = b) :
    slotBin w d = 1 := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ha
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hb
  have hw {z : Fin 25} {k : Fin 5} (h : (Finset.univ.filter fun x => w x = z) = {k})
      (x : Fin 5) : w x = z ↔ x = k := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
      show x ∈ (Finset.univ.filter fun x => w x = z) ↔ x ∈ ({k} : Finset (Fin 5)) by rw [h]
  refine Finset.card_eq_one.mpr ⟨(i, j), Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change w i - w j = d
      rw [(hw hi _).mpr rfl, (hw hj _).mpr rfl, he]⟩
  rintro ⟨x, y⟩ h
  have hm (k : Fin 5) : w k ∈ support w := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨hx, hy⟩ := hu _ (hm x) _ (hm y) (Finset.mem_filter.mp h).2
  exact Prod.ext ((hw hi _).mp hx) ((hw hj _).mp hy)

private theorem no_slot {w : Fin 5 → Fin 25} {d a b : Fin 25}
    (hn : ¬ (a ∈ support w ∧ b ∈ support w))
    (hu : ∀ x ∈ support w, ∀ y ∈ support w, x - y = d → x = a ∧ y = b) :
    slotBin w d = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨i, j⟩ h
  have hm (k : Fin 5) : w k ∈ support w := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨hx, hy⟩ := hu _ (hm i) _ (hm j) (Finset.mem_filter.mp h).2
  exact hn ⟨hx ▸ hm i, hy ▸ hm j⟩

variable {u v : Fin 5 → Fin 25} {x : ℕ → ℕ} {t : ℕ}

private theorem only_edge (h : Allocation u v x t) {d : Fin 25} {e : ℕ × ℕ}
    (hn : ¬ (other (edges x d.val) e).testBit t = true)
    {a b : Fin 25} (hw : Within (support u) (support v) a b) (he : a - b = d) :
    a = point x e.1 ∧ b = point x e.2 := by
  obtain ⟨i, hi, rfl⟩ := h.covers _ hw.mem.1
  obtain ⟨j, hj, rfl⟩ := h.covers _ hw.mem.2
  have hm : (i, j) ∈ edges x d.val := h.edge.mpr ⟨hi, hj, he⟩
  by_cases hk : (i, j) = e
  · rw [← hk]
    exact ⟨rfl, rfl⟩
  exfalso
  apply hn
  refine union_iff.mpr ⟨(i, j), hm, ?_⟩
  rw [ite_eq_right (mt beq_iff_eq.mp hk)]
  exact (h.together hi hj).mpr hw

theorem Allocation.not_lonely (h : Allocation u v x t) (hp : Pattern u v)
    {d : Fin 25} (hd : d ≠ 0) : ¬ (lonely (edges x d.val)).testBit t = true := by
  intro hl
  obtain ⟨e, he, hk⟩ := union_iff.mp hl
  obtain ⟨hi, hj, hd'⟩ := h.edge.mp he
  obtain ⟨hs, hn⟩ := (omit_iff h.small).mp hk
  have hu (a) (ha : a ∈ support u) (b) (hb : b ∈ support u) :=
    only_edge h hn (Or.inl ⟨ha, hb⟩)
  have hv (a) (ha : a ∈ support v) (b) (hb : b ∈ support v) :=
    only_edge h hn (Or.inr ⟨ha, hb⟩)
  apply hp.2.2.2.2.1 d hd
  rcases (h.unique hi hj).mp hs with ⟨⟨ha, hb⟩, hz⟩ | ⟨⟨ha, hb⟩, hz⟩
  · rw [one_slot hd' ha hb hu, no_slot hz hv, add_zero]
  rw [one_slot hd' ha hb hv, no_slot hz hu, zero_add]

end ConductorDescent.Plane
