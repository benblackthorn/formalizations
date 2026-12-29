module

public import RFT41OrdinaryRefinement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

theorem grow_small (n : ℕ) (r : cq (simplexQ.{u} n) (n + 1))
    (v : (chains (s ∪ t)).X n) (hv : v ∈ smallRange s t n) :
    grow n r (TopCat.of (s ∪ t : Set A)) v ∈ smallRange s t (n + 1) := by
  obtain ⟨x, y, hxy⟩ := (ranges s t n v).mp hv
  let i := topInc (Set.subset_union_left : s ⊆ s ∪ t)
  let j := topInc (Set.subset_union_right : t ⊆ s ∪ t)
  change act i n x + act j n y = v at hxy
  rw [← hxy, map_add, grow_act, grow_act]
  exact (smallRange s t (n + 1)).add_mem (small_left s t _ _) (small_right s t _ _)

theorem small_fill (h : ∀ (n : ℕ) (x : (chains (s ∪ t)).X n), ∃ r : Raising.{u},
    refineOp r (TopCat.of (s ∪ t : Set A)) n x ∈ smallRange s t n) :
    Fills (comparison s t) := by
  intro n x hx
  let W := TopCat.of (s ∪ t : Set A)
  obtain ⟨r, hr⟩ := h n x
  refine ⟨grow n (r n) W x, ?_⟩
  rw [refine_read] at hr
  cases n with
  | zero =>
    rw [before_zero] at hr
    exact hr
  | succ q =>
    rw [before_succ, add_right_comm] at hr
    have hbd : bd W q x ∈ smallRange s t q := hx
    have hf := (smallRange s t (q + 1)).sub_mem hr (grow_small s t q (r q) _ hbd)
    rw [add_sub_cancel_right] at hf
    exact hf

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
