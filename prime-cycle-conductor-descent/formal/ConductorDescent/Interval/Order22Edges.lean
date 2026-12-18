module

public import ConductorDescent.Interval.Order22Sites

/-!
# Two kinds of directed edges

Separate edges between full blocks from edges incident with
one of the singletons. There are twelve of each kind.
-/

public section

namespace ConductorDescent.Interval.Order22

universe u v

open Boundary Finset Time Strict
open scoped Classical

open SmallNorm

/-- The three indices of full blocks. -/
@[expose]
def full : Finset (Fin 4) := {1, 2, 3}

/-- The full-to-full directed edges in both rows. -/
@[expose]
def inner : Finset (Edge 4 4) := full.offDiag.disjSum full.offDiag

/-- The directed edges incident with a singleton in either row. -/
@[expose]
def outer : Finset (Edge 4 4) := edges 4 4 \ inner

variable {k : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ} {z : ℂ}
    {e : Edge 4 4} {U : Table A} {V : Table B}

/-- The pair of site sets joined by an edge. -/
@[expose]
noncomputable def ends (U : Table A) (V : Table B) : Edge 4 4 → Finset G × Finset G :=
  Sum.elim (fun e => (sites U e.1, sites U e.2)) (fun e => (sites V e.1, sites V e.2))

theorem ends_disjoint (U : Table A) (V : Table B) (h : e ∈ edges 4 4) :
    Disjoint (ends U V e).1 (ends U V e).2 := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · exact disjoint_left.mpr fun _ x y => (mem_offDiag.mp (inl_mem_disjSum.mp h)).2.2
      ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
  exact disjoint_left.mpr fun _ x y => (mem_offDiag.mp (inr_mem_disjSum.mp h)).2.2
    ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)

theorem dimensions (U : Table A) (V : Table B) (e : Edge 4 4) :
    ((ends U V e).1.card, (ends U V e).2.card) = edgeSizes widths widths e := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · exact Prod.ext (U.width i) (U.width j)
  exact Prod.ext (V.width i) (V.width j)

theorem sizes (U : Table A) (V : Table B) :
    (∀ e ∈ inner, (ends U V e).1.card = 7 ∧ (ends U V e).2.card = 7) ∧
    (∀ e ∈ outer, ((ends U V e).1.card = 1 ∧ (ends U V e).2.card = 7) ∨
      ((ends U V e).1.card = 7 ∧ (ends U V e).2.card = 1)) := by
  have left : ∀ e ∈ inner, edgeSizes widths widths e = (7, 7) := by decide
  have right : ∀ e ∈ outer, edgeSizes widths widths e = (1, 7) ∨
      edgeSizes widths widths e = (7, 1) := by decide
  refine ⟨fun e h => Prod.mk.inj ((dimensions U V e).trans (left e h)), fun e h => ?_⟩
  exact (right e h).imp (fun eq => Prod.mk.inj ((dimensions U V e).trans eq))
    (fun eq => Prod.mk.inj ((dimensions U V e).trans eq))

variable [Group G]

/-- Products at label z and lag t supplied by a specified set of edges. -/
@[expose]
noncomputable def supplied (U : Table A) (V : Table B)
    (E : Finset (Edge 4 4)) (z : ℂ) (t : G) : ℕ :=
  ∑ e ∈ E with edgeRatio U V e = z, cuts (ends U V e).1 (ends U V e).2 t

theorem decomposition (hk : k ≠ 0) (pair : (A, B) ∈ legendrePairs k G)
    (U : Table A) (V : Table B) (ne : z ≠ 1) (t : G) :
    powerCount 7 z (rowBag (correctedList A B t)) =
      supplied U V inner z t + supplied U V outer z t := by
  rw [corrected_power, ite_eq_right (Ne.symm ne), zero_add,
    products_sum hk pair.1 U ne, products_sum hk pair.2.1 V ne,
    supplied, supplied, sum_filter, sum_filter, ← sum_union (by decide : Disjoint inner outer),
    show inner ∪ outer = edges 4 4 by decide, edges, sum_disjSum]
  rfl

end ConductorDescent.Interval.Order22
