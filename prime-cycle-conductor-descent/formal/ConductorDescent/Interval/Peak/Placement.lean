module

public import ConductorDescent.Interval.Peak.MixedPair
public import ConductorDescent.Interval.Peak.Parity

/-!
# The odd slots and the unmarked even slot
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Rectangle

variable {H : Finset G} {a : Fin 3 → ℤ} {i : Fin 3}

omit [Group G] in
theorem slot_inside (R : Slots p (Fin 3) G) (h : Odd (a i)) :
    R.sites (some i) ⊆ oddSites (R.lift a) := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,by rw [Slots.lift,R.mem_sites.mp hz]; exact h⟩

theorem slot_even (R : Slots p (Fin 3) G) (h : ¬Odd (a i)) (pos : 0 < p)
    (m : Marked p G H (oddSites (R.lift a)) (R.sites none)) :
    R.sites (some i) = free (oddSites (R.lift a)) (R.sites none) := by
  refine eq_of_subset_of_card_le ?_ (by rw [m.size];simpa using (R.card_sites pos (some i)).ge)
  intro z hz
  refine mem_sdiff.mpr ⟨mem_compl.mpr ?_,?_⟩
  · intro bad
    have o := (mem_filter.mp bad).2
    rw [Slots.lift,R.mem_sites.mp hz] at o
    exact h o
  rw [R.mem_sites,R.mem_sites.mp hz]
  simp

end Rectangle

end ConductorDescent.Interval.Peak
