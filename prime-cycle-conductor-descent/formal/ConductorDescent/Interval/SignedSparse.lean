module

public import ConductorDescent.Interval.SignedMarkedHits

/-!
# No short cycle in a sparsely supplied direction

In particular the two rows at sixteen have at most two mixed
directions per negative row and two singleton terms per positive row.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z : ℂ}

theorem Tile.cost_marks (tile : Tile k A B t r z)
    (L : Layout k A) (R : Layout k B) (hk : 0 < k) (dv : r ∣ 35) (ne : z ^ 35 ≠ 1) :
    cost L R t (cycleBag r z) ≤ (L.marks (z ^ 35)).card + (R.marks (z ^ 35)).card := by
  let U := (cycleBag r z).filter fun v => v ∉ free L R t
  have sub : U.toFinset ⊆ L.special t (z ^ 35) ∪ R.special t (z ^ 35) := by
    intro v hv
    obtain ⟨mem,miss⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hv)
    have eq := cycle_label tile.prime dv mem
    obtain ⟨(_ | x) | (_ | x),_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le tile.sub mem)
    · exact (miss (mem_insert_self _ _)).elim
    · apply mem_union_left
      refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,eq,?_⟩,rfl⟩
      by_contra! d
      exact miss (mem_insert_of_mem (mem_union_left _ (mem_image.mpr
        ⟨x,mem_filter.mpr ⟨mem_univ _,d⟩,rfl⟩)))
    · exact (miss (mem_insert_self _ _)).elim
    apply mem_union_right
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,eq,?_⟩,rfl⟩
    by_contra! d
    exact miss (mem_insert_of_mem (mem_union_right _ (mem_image.mpr
      ⟨x,mem_filter.mpr ⟨mem_univ _,d⟩,rfl⟩)))
  have nd : U.Nodup := (tile.nodup hk).filter _
  change U.card ≤ _
  rw [← Multiset.toFinset_card_of_nodup nd]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (L.special_bound hk ne t) (R.special_bound hk ne t)))

theorem Sparse.contradiction (s : Sparse L R (z ^ 35)) (hk : 0 < k)
    (least : 5 = k.minFac) (tile : Tile k A B t r z) (dv : r ∣ 35)
    (ne : z ^ 35 ≠ 1) : False := by
  have good := nontrivial_ratio hk least (letter_pow tile.letter) ne
  have size := cost_size L R t (tile.nodup hk)
  rw [card_cycleBag] at size
  have cover : (cycleBag r z).toFinset ∩ free L R t ⊆
      ((cycleBag r z).toFinset ∩ L.core t) ∪ ((cycleBag r z).toFinset ∩ R.core t) := by
    rw [← inter_union_distrib_left]
    intro v hv
    obtain ⟨mem,h⟩ := mem_inter.mp hv
    refine mem_inter.mpr ⟨mem,(mem_insert.mp h).resolve_left ?_⟩
    rintro rfl
    exact ne ((cycle_label tile.prime dv (Multiset.mem_toFinset.mp mem)).symm.trans
      (one_pow _))
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have a := L.without_equal hk tile.prime dv ne (fun e => s.1 (mem_union_left _ e)) t
  have b := R.without_equal hk tile.prime dv ne (fun e => s.1 (mem_union_right _ e)) t
  have low := least.trans_le (Nat.minFac_le_of_dvd tile.prime.two_le tile.divides)
  rcases s.2 with n | few
  · have la := L.shape
    have lb := R.shape
    unfold Shape at la lb
    have := tile.cost_le L R
    have := triangle_directions (m := 35) L.label (L.nz hk) good
    have := triangle_directions (m := 35) R.label (R.nz hk) good
    omega
  have := tile.cost_marks L R hk dv ne
  omega

end ConductorDescent.Interval.SignedEven
