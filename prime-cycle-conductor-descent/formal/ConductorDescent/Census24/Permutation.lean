module

public import ConductorDescent.Census24.Labels

/-!
# Coverage of the combined address interval

Strict comparison makes the addresses distinct. Bounds and the
length test therefore show that every menu entry occurs.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Group → Rectangle

variable {l : List ℕ} {f : ℕ → ℕ}

theorem covered {n : ℕ} (h : l.Pairwise (Precedes f)) (hl : l.length = n)
    (hb : ∀ x ∈ l, index x < n) (i : ℕ) (hi : i < n) : ∃ x ∈ l, index x = i := by
  have hn : (l.map index).Nodup := List.pairwise_map.mpr (h.imp (fun h => h.ne))
  have he : (l.map index).toFinset = range n := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
      exact mem_range.mpr (hb x hx)
    rw [List.toFinset_card_of_nodup hn, List.length_map, hl, card_range]
  exact List.mem_map.mp (List.mem_toFinset.mp (he.symm ▸ mem_range.mpr hi))

theorem same_color (h : l.Pairwise (Precedes f)) {x y : ℕ}
    (hx : x ∈ l) (hy : y ∈ l) (he : f (index x) = f (index y)) :
    color x = color y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  rw [List.pairwise_iff_getElem] at h
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact (h i j hi hj lt).tie he
  · rfl
  exact ((h j i hj hi gt).tie he.symm).symm

theorem same_rectangle {g : List Rectangle} {i j c : ℕ}
    (h : listed g 0 i c = true) (k : listed g 1 j c = true) :
    ∃ p ∈ g, i ∈ p.1 ∧ j ∈ p.2 := by
  simp only [listed, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
    ite_true, Nat.one_ne_zero, ite_false, List.contains_iff_mem,
    Nat.sub_eq, List.getD_eq_getElem?_getD] at h k
  have hc : 2 ≤ c := by omega
  obtain ⟨_,h₁⟩ := h.resolve_left (by omega)
  obtain ⟨_,h₂⟩ := k.resolve_left (by omega)
  cases eq : g[c-2]? with
  | none => simp [eq] at h₁
  | some p =>
    refine ⟨p,List.mem_of_getElem? eq,?_⟩
    rw [eq] at h₁ h₂
    exact ⟨h₁,h₂⟩

end ConductorDescent.Census24
