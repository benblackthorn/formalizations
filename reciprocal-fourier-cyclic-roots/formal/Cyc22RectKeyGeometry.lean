module

public import Cyc22Shared93Supported
public import Cyc22GapThreeWaves
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Card

public section
open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet

theorem rect_cap11 (S : Finset Key) : S.card ≤ 11 := by
  have h := Finset.card_le_card (Finset.subset_univ S)
  rwa [Finset.card_univ,show Fintype.card Key = 11 by decide] at h

theorem rect_all_keys {S : Finset Key} (big : S.card = 11) : S = Finset.univ := by
  apply Finset.ext
  intro t
  refine ⟨fun _ => Finset.mem_univ _,?_⟩
  intro _
  by_contra fresh
  have bound := rect_cap11 (insert t S)
  rw [Finset.card_insert_of_notMem fresh,big] at bound
  omega

theorem rect_row_bound (q : ℂ) (L H : Shore) : (block q L H).rank ≤ L.card := by
  have law := (block q L H).transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at law
  rw [Matrix.rank_transpose,Module.finrank_pi,Fintype.card_coe] at law
  omega

theorem specializes_iff (q : ℂ) (x : ℂ) (r : Key) :
    specializes q x r ↔ ∃ c : Coeff, ev q c = x ∧ aug c = r := Iff.rfl

theorem specializes_of_eval_aug {q x : ℂ} {r : Key}
    (c : Coeff) (e : ev q c = x) (a : aug c = r) :
    specializes q x r := ⟨c,e,a⟩

theorem reduction_spec_iff {q : ℂ} (hq : IsPrimitiveRoot q 22) (x : ℂ) (r : Key) :
    (reduction hq).spec x r ↔ specializes q x r := Iff.rfl

end Cyc22.Rect
