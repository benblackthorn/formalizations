module

public import ConductorDescent.Census24.Refinement

/-!
# Counting fibres

A pair of complete frames determines at most one solution.
At each refinement the two independent shifts give a direct bound
on the cost of orienting the child columns.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

/-- Solutions with the two specified frames. -/
@[expose]
noncomputable def fibre (r : ℕ) (a b : Frame) : Finset Words :=
  solutions.filter fun P => Reads r P.1 a ∧ Reads r P.2 b

variable {r n : ℕ} {a b : Frame} {P : Words}

theorem mem_solutions : P ∈ solutions ↔ Valid P := by
  exact Set.Finite.mem_toFinset _

theorem mem_fibre : P ∈ fibre r a b ↔ Valid P ∧ Reads r P.1 a ∧ Reads r P.2 b :=
  mem_filter.trans (and_congr_left' mem_solutions)

theorem Reads.unique {w v : Word} (hw : Balanced w) (hv : Balanced v)
    (ha : Reads 24 w a) (hb : Reads 24 v a) : w = v := by
  funext x
  have hh := (ha.counts hw x.val_lt (v x)).symm.trans (hb.counts hv x.val_lt (v x))
  simpa only [single_column, ite_true, ite_eq_left_iff, Nat.zero_ne_one,
    imp_false, not_not] using hh

theorem leaf (a b : Frame) : (fibre 24 a b).card ≤ 1 := by
  apply card_le_one.mpr
  intro P hp Q hq
  obtain ⟨u,v,w⟩ := mem_fibre.mp hp
  obtain ⟨x,y,z⟩ := mem_fibre.mp hq
  exact Prod.ext (v.unique u.1 x.1 y) (w.unique u.2.1 x.2.1 z)

private theorem undo (P : Words) (u v : ZMod 24) :
    translate (-u) (-v) (translate u v P) = P := by
  ext x <;> simp [translate, shift, add_assoc]

theorem translations {s t : Finset Words}
    (h : ∀ P ∈ s, ∃ i < n, ∃ j < n, translate ↑(r*i) ↑(r*j) P ∈ t) :
    s.card ≤ n*n*t.card := by
  let cells := (range n ×ˢ range n) ×ˢ t
  have hc : cells.card = n*n*t.card := by simp [cells]
  rw [← hc]
  apply card_le_card_of_surjOn
    (fun p : (ℕ × ℕ) × Words => translate (-↑(r*p.1.1)) (-↑(r*p.1.2)) p.2)
  intro P hp
  obtain ⟨i,hi,j,hj,ht⟩ := h P hp
  refine ⟨((i,j),translate ↑(r*i) ↑(r*j) P),?_,undo _ _ _⟩
  exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,ht⟩

end ConductorDescent.Census24
