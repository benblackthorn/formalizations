module

public import ConductorDescent.Interval.ShapeMove

/-!
# The partner of each slot

Two occurrences exhaust their magnitude. A row with distinct
magnitudes therefore has one partner in the opposite row for
each of its three coordinates.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k : ℕ} {f : Place → Label k} {a b : Fin 3 → Label k}

theorem Paired.partner (h : Paired f) (i : Place) :
    ∃ j, i ≠ j ∧ Same (f i) (f j) := by
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < ((places f (f i)).erase i).card by
    rw [card_erase_of_mem (mem_places.mpr (Same.refl _)), (h i).2]
    decide)
  obtain ⟨ne, hit⟩ := mem_erase.mp hj
  exact ⟨j, ne.symm, (mem_places.mp hit).symm⟩

theorem Paired.two (h : Paired f) {i j t : Place} (ne : i ≠ j)
    (first : Same (f i) (f j)) (second : Same (f i) (f t)) : t = i ∨ t = j := by
  have sub : {i, j} ⊆ places f (f i) :=
    insert_subset (mem_places.mpr (Same.refl _))
      (singleton_subset_iff.mpr (mem_places.mpr first.symm))
  have eq := eq_of_subset_of_card_le sub (by rw [(h i).2]; simp [ne])
  have mem := mem_places.mpr second.symm
  rwa [← eq, mem_insert, mem_singleton] at mem

/-- Three different magnitudes in one row. -/
@[expose]
def Simple (a : Fin 3 → Label k) : Prop := ∀ i j, Same (a i) (a j) → i = j

theorem Simple.across (u : Simple a) (h : Paired (pair a b)) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, Same (b (σ i)) (a i) := by
  have all (i : Fin 3) : ∃ j, Same (b j) (a i) := by
    obtain ⟨j | j, ne, eq⟩ := h.partner (Sum.inl i)
    · exact (ne (congrArg Sum.inl (u _ _ eq))).elim
    exact ⟨j, eq.symm⟩
  choose g same using all
  have inj : Function.Injective g := by
    intro i j h
    exact u _ _ ((same i).symm.trans (h.symm ▸ same j))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), same⟩

theorem pick {i j : Fin 3} (ne : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
  let τ := Equiv.swap 0 i
  have zero : τ 0 = i := Equiv.swap_apply_left _ _
  have diff : (0 : Fin 3) ≠ τ.symm j := fun eq =>
    ne (zero.symm.trans ((congrArg τ eq).trans (τ.apply_symm_apply j)))
  refine ⟨(Equiv.swap 1 (τ.symm j)).trans τ, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) diff, zero]
  rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

end ConductorDescent.Interval.Shape
