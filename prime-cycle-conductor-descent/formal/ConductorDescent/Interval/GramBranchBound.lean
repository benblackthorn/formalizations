module

public import ConductorDescent.Interval.GramHarmonic
import Mathlib.Tactic.Ring

/-!
# A small common annihilator at every branch

The three arms exhaust the neighbours of the branch vertex.
Combining their recurrences gives one positive integer at most
four that kills the whole system of coefficients.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I] {R : Type*} [CommRing R]

namespace Data

variable {A : Data I} {u z x y w : V I} {S T U W : Finset (V I)} {m : V I → R}

private theorem neighbors_three (h : A.Harmonic S m)
    (a : A.Arm S z T x) (b : A.Arm S z U y) (c : A.Arm S z W w)
    (tu : Disjoint T U) (uw : Disjoint U W) (wt : Disjoint W T)
    (degree : (A.nbr S z).card = 3) : 2 * m z = m x + m y + m w := by
  have xy := a.different b tu
  have yw := b.different c uw
  have xw := a.different c wt.symm
  have subset : ({x, y, w} : Finset (V I)) ⊆ A.nbr S z := by
    refine insert_subset (mem_nbr.mpr ⟨a.sub a.start.1, a.start.2⟩) ?_
    exact insert_subset (mem_nbr.mpr ⟨b.sub b.start.1, b.start.2⟩)
      (singleton_subset_iff.mpr (mem_nbr.mpr ⟨c.sub c.start.1, c.start.2⟩))
  have eq := eq_of_subset_of_card_le subset (by simp [degree, xy, yw, xw])
  rw [h _ a.parent, ← eq]
  simp [xy, yw, xw, add_assoc]

private theorem rotate (a b c : ℤ) : det b c a = det a b c := by
  rw [det, det]
  ring

theorem Simple.annihilator [Nonempty I] (s : A.Simple u S) (h : A.Harmonic S m)
    (hz : z ∈ S) (degree : (A.nbr S z).card = 3) :
    ∃ D : ℤ, 0 < D ∧ D ≤ 4 ∧ ∀ v ∈ S, (D : R) * m v = 0 := by
  obtain ⟨T, U, W, x, y, w, a, b, c, tu, uw, wt, all⟩ := s.fork hz degree
  have eq := neighbors_three h a b c tu uw wt degree
  have eq' := neighbors_three h b c a uw wt tu degree
  have eq'' := neighbors_three h c a b wt tu uw degree
  have A₁ := branch_annihilator s h a b c eq
  have A₂ := branch_annihilator s h b c a eq'
  have A₃ := branch_annihilator s h c a b eq''
  have sizes := And.intro (card_pos.mpr (show T.Nonempty from ⟨_, a.start.1⟩))
    (And.intro (card_pos.mpr (show U.Nonempty from ⟨_, b.start.1⟩))
      (card_pos.mpr (show W.Nonempty from ⟨_, c.start.1⟩)))
  refine ⟨_, branch_det s a b c tu uw wt, det_le (by omega) (by omega) (by omega), fun v hv => ?_⟩
  rcases all v hv with rfl | tv | uv | wv
  · exact A₁.1
  · exact A₁.2 _ tv
  · rw [← rotate]
    exact A₂.2 _ uv
  · rw [rotate]
    exact A₃.2 _ wv

end Data

end ConductorDescent.Interval.Gram
