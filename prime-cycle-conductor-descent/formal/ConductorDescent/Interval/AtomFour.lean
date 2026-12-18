module

public import ConductorDescent.Interval.AtomSizes

/-!
# Four distinct translates of the minimizing set

Each has the same size, and any two meet in at most one point.
Even four translates give enough expansion for the crossing test.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {p : ℕ} {G : Type u} [CommGroup G] {B T : Finset G}

omit [CommGroup G] in
private theorem four {A B C D : Finset G}
    (ab : (A ∩ B).card ≤ 1) (ac : (A ∩ C).card ≤ 1) (ad : (A ∩ D).card ≤ 1)
    (bc : (B ∩ C).card ≤ 1) (bd : (B ∩ D).card ≤ 1) (cd : (C ∩ D).card ≤ 1) :
    A.card + B.card + C.card + D.card ≤ (A ∪ B ∪ C ∪ D).card + 6 := by
  have x := card_union_add_card_inter A B
  have y := card_union_add_card_inter (A ∪ B) C
  have z := card_union_add_card_inter (A ∪ B ∪ C) D
  rw [union_inter_distrib_right] at y
  rw [union_inter_distrib_right, union_inter_distrib_right] at z
  have := card_union_le (A ∩ C) (B ∩ C)
  have := card_union_le (A ∩ D) (B ∩ D)
  have := card_union_le (A ∩ D ∪ B ∩ D) (C ∩ D)
  omega

variable [Fintype G]

theorem Minimal.small (m : Minimal B T) (size : B.card = p) (pp : p.Prime)
    (lo : 11 ≤ p) (hi : p ≤ 17) (n : Fintype.card G = 4 * p - 1)
    (bound : (T * B).card ≤ T.card + p) : 2 * (T * B).card ≤ 3 * p := by
  by_contra! low
  have thin (x y : G) (h : x ≠ y) : (T * {x} ∩ (T * {y})).card ≤ 1 :=
    m.sparse _ _ (m.distinct pp lo hi n low bound h)
  obtain ⟨a, ha, b, hb, c, hc, d, hd, ab, ac, ad, bc, bd, cd⟩ :=
    three_lt_card.mp (by omega : 3 < B.card)
  have all := four (thin _ _ ab) (thin _ _ ac) (thin _ _ ad) (thin _ _ bc) (thin _ _ bd)
    (thin _ _ cd)
  have sub (x : G) (hx : x ∈ B) : T * {x} ⊆ T * B :=
    mul_subset_mul_left (singleton_subset_iff.mpr hx)
  have cover := card_le_card (union_subset (union_subset (union_subset
    (sub a ha) (sub b hb)) (sub c hc)) (sub d hd))
  simp only [card_mul_singleton] at all
  omega

end ConductorDescent.Interval.Atom
