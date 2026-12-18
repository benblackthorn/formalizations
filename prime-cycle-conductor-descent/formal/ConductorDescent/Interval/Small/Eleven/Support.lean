module

public import ConductorDescent.Interval.Small.Eleven.Gram
import ConductorDescent.SmallNorm.InverseCounts

/-!
# Parity and vanishing on the support of an active wave
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ} {W : G → ℂ}


/-- Support of W, consisting of lags with a nonzero wave coefficient. -/
@[expose]
noncomputable def live (W : G → ℂ) : Finset G := univ.filter (fun t => W t ≠ 0)

/-- Multiset of the nonzero coefficients of W, counted once per active lag. -/
@[expose]
noncomputable def terms (W : G → ℂ) : Multiset ℂ := (live W).val.map W

omit [Group G] in
theorem member : t ∈ live W ↔ W t ≠ 0 := by simp [live]

omit [Group G] in
theorem mass (W : G → ℂ) : (terms W).card = (live W).card := by simp [terms]

omit [Group G] in
theorem occurrence : z ∈ terms W ↔ ∃ t ∈ live W, W t = z := by
  simp only [terms,Multiset.mem_map,mem_val]

namespace Wave

variable (h : Wave k q A B W)
include h

theorem bound : (live W).card ≤ 10 := by
  have sub : live W ⊆ univ.erase 1 := by
    intro t ht
    exact mem_erase.mpr ⟨fun eq => member.mp ht (eq.symm ▸ h.zero),mem_univ _⟩
  exact (card_le_card sub).trans (by rw [card_erase_of_mem (mem_univ 1),card_univ,h.size])

theorem even : 2 ∣ (live W).card := by
  rw [live,card_filter]
  apply even_inverse (by rw [h.size]; decide)
  · simp [h.zero]
  intro t
  simp [h.inverse]

theorem valid : AllLetters k (terms W) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := occurrence.mp hz
  exact (h.term t).resolve_left (member.mp ht)

theorem stable (a : z ∈ terms W) : z⁻¹ ∈ terms W := by
  obtain ⟨t,ht,rfl⟩ := occurrence.mp a
  have eq : W t⁻¹ = (W t)⁻¹ :=
    (h.inverse t).trans (star_eq_inv h.odd.pos.ne' ((h.term t).resolve_left (member.mp ht)))
  exact occurrence.mpr ⟨_,member.mpr (eq.symm ▸ inv_ne_zero (member.mp ht)),eq⟩

theorem cycles : Cycles k (terms W) := by
  apply short_zero_cycles h.odd h.least _ h.valid ((mass W).trans_le (h.bound.trans (by decide)))
  change ∑ t ∈ live W, W t = 0
  rw [← h.total]
  apply sum_subset (subset_univ _)
  intro t _ miss
  exact Classical.byContradiction fun ne => miss (member.mpr ne)

end Wave

end ConductorDescent.Interval.Small.ElevenSites
