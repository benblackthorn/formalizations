module

public import ConductorDescent.SmallNorm.TernarySites

/-!
# Finding a useful lag in common

The two sets of useful lags both have at least six members.
Rotating one set preserves its size, so they must intersect.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Finset Fin.CommRing

universe u

private theorem dense0To175 : denseRange 0 175 = true := by decide +kernel

private theorem dense175To350 : denseRange 175 175 = true := by decide +kernel

private theorem dense350To525 : denseRange 350 175 = true := by decide +kernel

private theorem dense525To700 : denseRange 525 175 = true := by decide +kernel

private theorem dense700To875 : denseRange 700 175 = true := by decide +kernel

private theorem dense875To1050 : denseRange 875 175 = true := by decide +kernel

private theorem dense1050To1225 : denseRange 1050 175 = true := by decide +kernel

private theorem dense1225To1404 : denseRange 1225 179 = true := by decide +kernel

private theorem dense1404To1422 : denseRange 1404 18 = true := by decide +kernel

private theorem dense1422To1430 : denseRange 1422 8 = true := by decide +kernel

private theorem dense1430To1440 : denseRange 1430 10 = true := by decide +kernel

private theorem dense1440To1449 : denseRange 1440 9 = true := by decide +kernel

private theorem dense1449To1464 : denseRange 1449 15 = true := by decide +kernel

private theorem dense1464To1480 : denseRange 1464 16 = true := by decide +kernel

private theorem dense0To350 : denseRange 0 350 = true :=
  @dense_join 0 175 175 dense0To175 dense175To350

private theorem dense350To700 : denseRange 350 350 = true :=
  @dense_join 350 175 175 dense350To525 dense525To700

private theorem dense700To1050 : denseRange 700 350 = true :=
  @dense_join 700 175 175 dense700To875 dense875To1050

private theorem dense1050To1404 : denseRange 1050 354 = true :=
  @dense_join 1050 175 179 dense1050To1225 dense1225To1404

private theorem dense1404To1430 : denseRange 1404 26 = true :=
  @dense_join 1404 18 8 dense1404To1422 dense1422To1430

private theorem dense1430To1449 : denseRange 1430 19 = true :=
  @dense_join 1430 10 9 dense1430To1440 dense1440To1449

private theorem dense1449To1480 : denseRange 1449 31 = true :=
  @dense_join 1449 15 16 dense1449To1464 dense1464To1480

private theorem dense0To700 : denseRange 0 700 = true :=
  @dense_join 0 350 350 dense0To350 dense350To700

private theorem dense700To1404 : denseRange 700 704 = true :=
  @dense_join 700 350 354 dense700To1050 dense1050To1404

private theorem dense1404To1449 : denseRange 1404 45 = true :=
  @dense_join 1404 26 19 dense1404To1430 dense1430To1449

private theorem dense0To1404 : denseRange 0 1404 = true :=
  @dense_join 0 700 704 dense0To700 dense700To1404

private theorem dense1404To1480 : denseRange 1404 76 = true :=
  @dense_join 1404 45 31 dense1404To1449 dense1449To1480

private theorem dense0To1480 : denseRange 0 1480 = true :=
  @dense_join 0 1404 76 dense0To1404 dense1404To1480

theorem Item.abundant {x : Item} (ok : x.retained = true) (h : dense x.n) : x.many := by
  obtain ⟨i, rfl⟩ := Item.mem ok
  exact dense_mem dense0To1480 (Nat.zero_le _) i.isLt h

theorem common_site {x y : Item} (a : x.many) (b : y.many) (j : Fin 10) :
    ∃ i, x.useful i ∧ y.useful (i + j) := by
  let X := univ.filter x.useful
  let Y := univ.filter (fun i => y.useful (i + j))
  have right : 6 ≤ Y.card := by
    have e : Y.card = (univ.filter y.useful).card := by
      rw [show Y = univ.filter (fun i => y.useful (i + j)) from rfl,
        card_filter, card_filter]
      exact Equiv.sum_comp (Equiv.addRight j) (fun i => if y.useful i then 1 else 0)
    exact e.symm ▸ b
  have left : 6 ≤ X.card := a
  have eq := card_union_add_card_inter X Y
  have lim : (X ∪ Y).card ≤ 10 := by simpa using (card_le_univ (X ∪ Y))
  obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (X ∩ Y).card)
  rw [mem_inter] at hi
  exact ⟨i, (mem_filter.mp hi.1).2, (mem_filter.mp hi.2).2⟩

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
