module

public import ConductorDescent.Interval.SignedEdges
import ConductorDescent.Interval.AssemblyBags

/-!
# A cycle seeing all labels off the triangles

Each label missing from the triangles requires one singleton term in
each outside cycle. The missing labels occur in inverse pairs. Thus
an outside cycle costing at most one already has every label on the
two triangles.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {h z : ℂ}

theorem corrected_swap (A B : G → ℂ) (t : G) :
    rowBag (correctedList B A t) = rowBag (correctedList A B t) := by
  rw [Assembly.corrected,Assembly.corrected,add_comm (products t B)]

theorem Tiled.swap (h : Tiled k A B) : Tiled k B A := by
  intro t ne
  rw [corrected_swap]
  exact h t ne

theorem Tile.swap (tile : Tile k A B t r z) : Tile k B A t r z := by
  refine ⟨tile.prime,tile.divides,tile.letter,?_⟩
  rw [corrected_swap]
  exact tile.tail

theorem Layout.sees (hk : 0 < k) (hit : z ∈ L.core t) (ne : z ^ 35 ≠ 1) :
    z ^ 35 ∈ L.edges := by
  obtain ⟨i,j,x,hx,hy,rfl⟩ := Layout.mem_core.mp hit
  have dir := L.dir hk (dvd_refl 35) hx hy rfl
  exact L.dir_mem dir (L.offdiag hk ne dir)

theorem free_sees (hk : 0 < k) (hit : z ∈ free L R t) (ne : z ^ 35 ≠ 1) :
    z ^ 35 ∈ L.edges ∪ R.edges := by
  rcases mem_insert.mp hit with rfl | c
  · exact (ne (one_pow _)).elim
  exact mem_union.mpr ((mem_union.mp c).imp (fun a => Layout.sees hk a ne)
    (fun b => Layout.sees hk b ne))

theorem Tile.expense (tile : Tile k A B t r z) (L : Layout k A) (R : Layout k B)
    (hk : 0 < k) (least : 5 = k.minFac) (big : 11 ≤ r) :
    ((axis r) \ (L.edges ∪ R.edges)).card ≤ cost L R t (cycleBag r z) := by
  let D := (cycleBag r z).filter fun x => x ∉ free L R t
  have sub : axis r \ (L.edges ∪ R.edges) ⊆ D.toFinset.image (· ^ 35) := by
    intro v hv
    obtain ⟨axisV,miss⟩ := mem_sdiff.mp hv
    obtain ⟨x,hx,rfl⟩ := tile.at_label hk big (tile.base L R hk least big) axisV
    exact mem_image.mpr ⟨x,Multiset.mem_toFinset.mpr
      (Multiset.mem_filter.mpr ⟨hx,fun e => miss
        (free_sees hk e ((axis_mem tile.prime).mp axisV).1)⟩),rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (Multiset.toFinset_card_le _))

theorem Tile.small_cost (tile : Tile k A B t r z) (hk : 0 < k)
    (least : 5 = k.minFac) (big : 11 ≤ r)
    (few : cost L R t (cycleBag r z) ≤ 1) : axis r ⊆ L.edges ∪ R.edges := by
  intro v hv
  by_contra miss
  have rev : v⁻¹ ∉ L.edges ∪ R.edges := by
    intro e
    rcases mem_union.mp e with a | b
    · exact miss (mem_union_left _ (by simpa using L.inv_mem a))
    exact miss (mem_union_right _ (by simpa using R.inv_mem b))
  have bound := (tile.expense L R hk least big).trans few
  exact (axis_good tile.prime big hv).diff (card_le_one.mp bound _
    (mem_sdiff.mpr ⟨axis_inv tile.prime hv,rev⟩) _ (mem_sdiff.mpr ⟨hv,miss⟩))

theorem Tile.limit (tile : Tile k A B t r z) (L : Layout k A) (R : Layout k B)
    (hk : 0 < k) (least : 5 = k.minFac) (big : 11 ≤ r) :
    r ≤ 13 + 2 * (L.s + R.s) := by
  have e := (tile.expense L R hk least big).trans (tile.cost_le L R)
  have upper := (card_union_le _ _).trans (Nat.add_le_add L.edges_bound R.edges_bound)
  have c := card_sdiff_add_card_inter (axis r) (L.edges ∪ R.edges)
  rw [axis_size tile.prime] at c
  have := card_le_card (inter_subset_right (s₁ := axis r) (s₂ := L.edges ∪ R.edges))
  omega

end ConductorDescent.Interval.SignedEven
