module

public import ConductorDescent.Interval.FifthImages

/-!
# The two triangles at one cycle

The fifth powers on a cycle of prime length r larger than five
are distinct. Their rth powers coincide. Away from the base coset
only four ordinary directions can supply them.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r q : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z w : ℂ}

theorem Layout.on_side (hk : 0 < k) (p : L.Pentagons) (mem : w ∈ L.core t)
    (ne : w ^ 5 ≠ 1) (eq : w ^ (5*r) = z ^ (5*r)) :
    w ^ 5 ∈ L.values (L.sides (5*r) (z ^ (5*r))) := by
  obtain ⟨i,j,e,diff⟩ := Layout.ordinary hk p mem ne
  exact mem_image.mpr ⟨(i,j),(L.sides_mem _ _).mpr
    ⟨by rw [pow_mul,pow_mul,← div_pow,e,← pow_mul,eq],diff⟩,e⟩

theorem Tile.supply (tile : Tile k A B t r z) (hk : 0 < k)
    (l : L.Pentagons) (u : R.Pentagons) (big : 7 ≤ r) :
    r ≤ (if z ^ (5*r) = 1 then 1 else 0) + (L.sides (5*r) (z ^ (5*r))).card +
      (R.sides (5*r) (z ^ (5*r))).card + cost L R t (cycleBag r z) := by
  let S : Finset ℂ := if z ^ (5*r) = 1 then {1} else ∅
  let D := L.sides (5*r) (z ^ (5*r))
  let E := R.sides (5*r) (z ^ (5*r))
  have size : S.card = if z ^ (5*r) = 1 then 1 else 0 := by unfold S; split <;> simp
  have high : (S ∪ L.values D ∪ R.values E).card ≤ S.card + D.card + E.card :=
    (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _)) card_image_le)
  rw [← size]
  refine (tile.fifth_bound hk big _ ?_).trans (Nat.add_le_add_right high _)
  intro x hx e
  have eq := cycle_label tile.prime (dvd_mul_left r 5) hx
  by_cases ne : x ^ 5 = 1
  · have a : z ^ (5*r) = 1 := eq.symm.trans (by rw [pow_mul,ne,one_pow])
    exact mem_union_left _ (mem_union_left _ (by simp [S,a,ne]))
  rcases mem_insert.mp e with rfl | e
  · exact (ne (one_pow _)).elim
  rcases mem_union.mp e with left | right
  · exact mem_union_left _ (mem_union_right _ (Layout.on_side hk l left ne eq))
  exact mem_union_right _ (Layout.on_side hk u right ne eq)

theorem Tile.nonbase (tile : Tile k A B t r z) (hk : 0 < k) (least : 5 = k.minFac)
    (l : L.Pentagons) (u : R.Pentagons) (big : 7 ≤ r) (ne : z ^ (5*r) ≠ 1) :
    r ≤ 4 + cost L R t (cycleBag r z) := by
  have good := nontrivial_ratio hk least (letter_pow tile.letter) ne
  have h := tile.supply hk l u big
  rw [ite_eq_right ne] at h
  have := L.sides_two (m := 5*r) hk good
  have := R.sides_two (m := 5*r) hk good
  omega

theorem Tile.cheap (tile : Tile k A B t r z) (hk : 0 < k) (least : 5 = k.minFac)
    (l : L.Pentagons) (u : R.Pentagons) (big : 11 ≤ r)
    (few : cost L R t (cycleBag r z) ≤ 1) :
    L.Flat (5*r) ∧ R.Flat (5*r) := by
  have hi : 7 ≤ r := by omega
  have h := tile.supply hk l u hi
  have eq : z ^ (5*r) = 1 := by
    by_contra ne
    have := tile.nonbase hk least l u hi ne
    omega
  rw [eq,ite_eq_left rfl] at h
  have := L.sides_six (5*r) 1
  have := R.sides_six (5*r) 1
  constructor
  · by_contra v
    have := L.sides_one hk v
    omega
  by_contra v
  have := R.sides_one hk v
  omega

theorem Tile.low (tile : Tile k A B t r z) (hk : 0 < k)
    (l : L.Pentagons) (u : R.Pentagons) (big : 7 ≤ r) :
    r ≤ 13 + cost L R t (cycleBag r z) := by
  have h := tile.supply hk l u big
  have := L.sides_six (5*r) (z ^ (5*r))
  have := R.sides_six (5*r) (z ^ (5*r))
  split at h <;> omega

end ConductorDescent.Interval.SignedEven
