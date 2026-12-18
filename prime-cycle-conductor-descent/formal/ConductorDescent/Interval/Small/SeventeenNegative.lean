module

public import ConductorDescent.Interval.Small.FarBlocks
import ConductorDescent.Interval.Small.SeventeenLag

/-!
# Excluding a negative 7 + 11 row when both rows have an eleven-block
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {S T U V : Finset G} {t : G}

private theorem align_77 (n : Fintype.card G = 17) (dis : Disjoint S T)
    (l : Block A 7 S) (u : Block A 11 T) (size : 18 ≤ S.card + T.card + 1)
    (x : G) (hx : x ∈ S) (y : G) (hy : y ∈ T) (e : A x ^ 77 = A y ^ 77) :
    ∀ i, A i ^ 77 = A x ^ 77 := by
  have high := card_le_univ (S ∪ T)
  rw [card_union_of_disjoint dis] at high
  have all : S ∪ T = univ := eq_univ_of_card _ (by rw [card_union_of_disjoint dis]; omega)
  intro i
  rcases mem_union.mp (show i ∈ S ∪ T by rw [all]; exact mem_univ i) with a | b
  · rw [show 77 = 7 * 11 from rfl, pow_mul, pow_mul, l.2 _ a _ hx]
  rw [e, show 77 = 11 * 7 from rfl, pow_mul, pow_mul, u.2 _ b _ hy]

variable [Group G]

theorem no_seventeen_negative (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 17)
    (pair : (A, B) ∈ legendrePairs k G) (left : Double k 7 11 A)
    (right : Double k r 11 B) : False := by
  have row : IsRow k A := pair.1
  obtain ⟨S, T, dis, l, u, lo, hi, size, _⟩ := left.blocks ko.pos.ne'
  by_cases far : ∀ x ∈ S, ∀ y ∈ T, A x ^ (7 * 11) ≠ A y ^ (7 * 11)
  · have cap := far_blocks (B := B) (m := 4) ko.pos.ne' row left.left left.right
      (by decide) dis l u far (by
        intro t nt
        obtain ⟨L, h, _, _, count⟩ := at_seventeen ko least n pair left right nt
        exact ⟨L, h, by omega⟩)
    rcases le_or_gt 7 S.card with big | small
    · have := (Nat.mul_le_mul big (show 10 ≤ T.card by omega)).trans cap
      omega
    have := (Nat.mul_le_mul (show 6 ≤ S.card by omega) (show 11 ≤ T.card by omega)).trans cap
    omega
  push Not at far
  obtain ⟨x, hx, y, hy, eq⟩ := far
  have aligned := align_77 n dis l u size x hx y hy eq
  have cap := rectangle_bound (B := B) (m := 2) ko.pos.ne' row left.left left.right
    (by decide) dis l u (by
      intro t nt
      obtain ⟨L, h, total, hit, count⟩ := at_seventeen ko least n pair left right nt
      have high := count_77 ko.pos least h
      rw [ite_eq_left hit, total, corrected_count] at high
      have full : powerCount 77 (A x ^ 77) (rowBag A) = 17 := by
        rw [powerCount_row]
        simp [aligned, n]
      have := overlap_bound ko.pos.ne' row 77 (A x ^ 77) t
      exact ⟨L, h, by omega⟩)
  have := (Nat.mul_le_mul (show 5 ≤ S.card - 1 by omega)
    (show 9 ≤ T.card - 1 by omega)).trans cap
  omega

end ConductorDescent.Interval.Small
