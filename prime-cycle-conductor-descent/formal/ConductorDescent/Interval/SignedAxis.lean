module

public import ConductorDescent.Interval.SignedVisible

/-!
# An outside prime requires a full axis of ordinary edges

Force a cycle on a mixed edge whose label has no equal-length
edge. A missing inverse pair on that axis would cost two, while
the rectangle has forced a cycle costing less.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {h : ℂ}

omit [Group G] in
theorem no_lines (hk : 0 < k) (ne : h ≠ 1) (diff : h ∉ L.equal ∪ R.equal) (q : ℕ) :
    (lines L R 35 q h).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact diff (mem_union.mpr ((mem_union.mp hz).imp
    (L.equal_of_line hk ne) (R.equal_of_line hk ne)))

private theorem covered (L : Layout k A) (R : Layout k B) (hk : 0 < k)
    (least : 5 = k.minFac) (tiles : Tiled k A B) (rp : r.Prime)
    (mem : h ∈ axis r) (diff : h ∉ L.equal ∪ R.equal) (edge : h ∈ L.edges) :
    axis r ⊆ L.edges ∪ R.edges := by
  obtain ⟨P,e⟩ := L.select (L.exact_edge edge (fun u => diff (mem_union_left _ u)))
  have hit : P.step ∈ axis r := by
    rcases e with w | w
    · rwa [w]
    rw [w]
    exact axis_inv rp mem
  have empty : (lines L R 35 5 P.step).card = 0 := by
    have zero := no_lines hk ((axis_mem rp).mp mem).1 diff 5
    rcases e with w | w
    · rwa [w]
    rwa [w,line_reverse]
  obtain ⟨t,_,q,z,tile,big,axisQ,small⟩ := P.force R hk least tiles ((axis_mem rp).mp hit).1
  have same := axis_unique rp tile.prime hit ((axis_mem tile.prime).mp axisQ).2
  rw [empty,ite_eq_left rfl] at small
  rw [← same]
  exact tile.small_cost hk least big (by omega)

theorem full_axis (L : Layout k A) (R : Layout k B) (hk : 0 < k)
    (least : 5 = k.minFac) (tiles : Tiled k A B) (mix : L.p ≠ L.q ∨ R.p ≠ R.q)
    {t : G} {q : ℕ} {z : ℂ} (tile : Tile k A B t q z) (big : 11 ≤ q) :
    ∃ r, r.Prime ∧ 11 ≤ r ∧ axis r ⊆ L.edges ∪ R.edges := by
  obtain ⟨r,rp,b,h,mem,diff,hit⟩ := tile.visible L R hk least big mix
  refine ⟨r,rp,b,?_⟩
  rcases mem_union.mp hit with left | right
  · exact covered L R hk least tiles rp mem diff left
  rw [union_comm] at diff ⊢
  exact covered R L hk least tiles.swap rp mem diff right

end ConductorDescent.Interval.SignedEven
