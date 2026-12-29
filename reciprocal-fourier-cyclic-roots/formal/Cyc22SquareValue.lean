module

public import Cyc22SquareFlip

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

/-- Cells at the specified width with deficient Fourier rank. -/
@[expose] noncomputable def losses (q : ℂ) (m : ℕ) : Finset Cell :=
  (width m).filter fun p => (subFourier q p.1 p.2).rank<m

/-- Cells whose Fourier rank falls short by at least two. -/
@[expose] noncomputable def twiceLost (q : ℂ) (m : ℕ) : Finset Cell :=
  (losses q m).filter fun p => (subFourier q p.1 p.2).rank+1<m

theorem loss_iff (q : ℂ) (m : ℕ) (p : Cell) :
    p∈losses q m ↔ p.1.card=m ∧ p.2.card=m ∧
      fitsBoth p ∧ (subFourier q p.1 p.2).rank<m := by
  simp only [losses,Finset.mem_filter,width_iff,and_assoc]

theorem on_width (q : ℂ) {m : ℕ} {p : Cell} (h : p∈width m) :
    contribution q p=(m:ℤ)-((subFourier q p.1 p.2).rank:ℤ) := by
  obtain ⟨a,b,_⟩ := (width_iff p m).mp h
  rw [same_pair,Orbit.signed_eq,Orbit.block_subFourier,a,b,min_self,←two_mul,pow_mul]
  norm_num

theorem losses_only (q : ℂ) (m : ℕ) :
    Wt q m=∑ p∈losses q m,contribution q p := by
  symm
  unfold Wt losses
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p h off
  have upper : (subFourier q p.1 p.2).rank≤p.2.card := by
    simpa using Matrix.rank_le_card_width (subFourier q p.1 p.2)
  have lower : ¬(subFourier q p.1 p.2).rank<m :=
    fun t => off (Finset.mem_filter.mpr ⟨h,t⟩)
  have a := ((width_iff p m).mp h).2.1
  rw [on_width q h]
  rw [a] at upper
  have eq := le_antisymm upper (le_of_not_gt lower)
  rw [eq,sub_self]

end Regular

end Grading

end Cyc22.Rect
