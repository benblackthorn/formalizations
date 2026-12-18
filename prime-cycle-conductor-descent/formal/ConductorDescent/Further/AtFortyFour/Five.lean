module

public import ConductorDescent.Further.AtFortyFour.Masks.Digits
import ConductorDescent.Further.AtFortyFour.Masks.Large

/-!
# The case of five at order 44

Three disjoint moving masks of size at least fifteen do not fit.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

variable {G : Type*} [Fintype G] [CommGroup G] {n : ℕ}

theorem no_five (H : Higher 5 n G) : False := by
  classical
  let S (x : G) := univ.filter fun i => digit H i = digit H x
  have lower (x) (hx : digit H x ≠ 0) : 15 ≤ (S x).card := by
    refine large_mask H.size (S x) ⟨x, by simp [S]⟩ ?_
    intro t
    have eq : S x ∩ move (S x) t =
        univ.filter fun i => digit H i = digit H x ∧ digit H (i*t) = digit H x := by
      ext i
      simp [S, mem_move]
    rw [eq]
    exact intersection H _ _ hx hx t
  have dis (x y) (ne : digit H x ≠ digit H y) : Disjoint (S x) (S y) := by
    rw [disjoint_left]
    exact fun i a b => ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := three_digits H
  have count := card_le_univ (S x ∪ S y ∪ S z)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis x z xz, dis y z yz⟩),
    card_union_of_disjoint (dis x y xy), H.size] at count
  have a := lower x hx
  have b := lower y hy
  have c := lower z hz
  omega

end ConductorDescent.FortyFour
