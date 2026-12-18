module

public import ConductorDescent.Applications.PlaneAllocation

/-!
# Encoding the signs on a class

Two distinct locations in a class carry one slot each. Their
residues are equal or opposite. A repeated location can carry
any residue. Use the low five digit choices for equality and
the high five for negation at the second location.
-/

public section

namespace ConductorDescent.Plane

open SharpData

variable {u v : Fin 5 → Fin 25} {f g : Fin 25 → Fin 5}
    {x : ℕ → ℕ} {t j : ℕ}

/-- Translate a location index to row and orientation. -/
@[expose]
def location (p : ℕ) : Slot := (decide (p < 2), decide (p % 2 = 0))

private theorem both_orientations (hp : Parity u v f g)
    {d : Fin 25} (hd : d ∈ classes u v) (q r : Slot)
    (hq : entry (count u) (count v) q d = 1) (hr : entry (count u) (count v) r d = 1) :
    entry f g q d = entry f g r d ∨ entry f g q d = -entry f g r d := by
  have ht := hp.2.2.2.2.2.2
  obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hd
  have hn : d ≠ 0 := by
    have := (Finset.mem_filter.mp hm).2
    rintro rfl
    simp at this
  rcases hh with he | he
  · exact ht _ he hn q r hq hr
  let inv (s : Slot) : Slot := (s.1, !s.2)
  have hi {α : Type} (a b : Fin 25 → α) (s : Slot) :
      entry a b (inv s) (-d) = entry a b s d := by
    rcases s with ⟨i, (_ | _)⟩ <;> simp [entry, inv]
  have hc := ht _ he (neg_ne_zero.mpr hn) (inv q) (inv r)
  simp only [hi] at hc
  exact hc hq hr

theorem slot_count (h : Allocation u v x t) (hj : j < 4)
    {p : ℕ} (hp : p < 4) :
    entry (count u) (count v) (location p) (point x (1 + j)) =
      multiplicity (digit t j) p := by
  have he (r : ℕ) (hr : r < 2) := h.counts r hr (1 + j) (by omega)
  have hf (r : ℕ) (hr : r < 2) := h.counts r hr (5 + j) (by omega)
  have h₁ : column (1 + j) = j := by unfold column; omega
  have h₅ : column (5 + j) = j := by unfold column; omega
  simp only [number, place, h₁, h₅, ite_eq_right (show 1 + j ≠ 0 by omega),
    ite_eq_right (show 5 + j ≠ 0 by omega), ite_eq_left (show 1 + j ≤ 4 by omega),
    ite_eq_right (show ¬5 + j ≤ 4 by omega), h.opposite j hj] at he hf
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl
  · exact (he 0 (by decide)).symm
  · exact (hf 0 (by decide)).symm
  · exact (he 1 (by decide)).symm
  exact (hf 1 (by decide)).symm

private theorem choices (m : ℕ) (hm : m < 10) (F : ℕ → Fin 5)
    (hc : ∀ p < 4, ∀ q < 4, multiplicity m p = 1 → multiplicity m q = 1 →
      F p = F q ∨ F p = -F q) :
    ∃ k < 10, ∀ p < 4, 0 < multiplicity m p →
      (F p).val = if firstLoc m = p ∨ k < 5 then k % 5 else (5 - k % 5) % 5 := by
  have hl : firstLoc m < 4 := by unfold firstLoc; split_ifs <;> decide
  have hr : lastLoc m < 4 := by unfold lastLoc; split_ifs <;> omega
  have hd : F (lastLoc m) = F (firstLoc m) ∨ F (lastLoc m) = -F (firstLoc m) := by
    by_cases he : firstLoc m = lastLoc m
    · exact Or.inl (by rw [he])
    exact hc _ hr _ hl (by simp [multiplicity, he]) (by simp [multiplicity, Ne.symm he])
  have hv : ∀ a : Fin 5, (-a).val = (5 - a.val) % 5 := by decide
  rcases hd with he | he
  · refine ⟨(F (firstLoc m)).val, by omega, fun p _ hp => ?_⟩
    unfold multiplicity at hp
    rw [ite_eq_left (Or.inr (F _).isLt), Nat.mod_eq_of_lt (F _).isLt]
    by_cases hh : firstLoc m = p
    · rw [hh]
    have hh' : lastLoc m = p := by split_ifs at hp <;> omega
    rw [← hh', he]
  refine ⟨(F (firstLoc m)).val + 5, by omega, fun p _ hp => ?_⟩
  unfold multiplicity at hp
  by_cases hh : firstLoc m = p
  · rw [ite_eq_left (Or.inl hh), hh]
    omega
  have hh' : lastLoc m = p := by split_ifs at hp <;> omega
  rw [ite_eq_right (not_or.mpr ⟨hh, by omega⟩), ← hh', he, hv]
  omega

theorem class_signs (h : Allocation u v x t) (hp : Parity u v f g) (hj : j < 4) :
    ∃ k < 10, ∀ p < 4, 0 < multiplicity (digit t j) p →
      (entry f g (location p) (point x (1 + j))).val =
        if firstLoc (digit t j) = p ∨ k < 5 then k % 5 else (5 - k % 5) % 5 := by
  refine choices (digit t j) (Nat.mod_lt _ (by decide))
    (fun p => entry f g (location p) (point x (1 + j))) ?_
  intro p hp' q hq he hf
  exact both_orientations hp (h.positive _ hj) (location p) (location q)
    ((slot_count h hj hp').trans he) ((slot_count h hj hq).trans hf)

end ConductorDescent.Plane
