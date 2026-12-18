module

public import ConductorDescent.SmallNorm.Agreements
public import ConductorDescent.SmallNorm.PrimeChanges

/-!
# Many agreements force a single label

When each nonidentity shift must change at least two labels with
at least s occurrences each, the total number of agreements is
limited. This rules out several labels for each companion at
seventeen.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m s : ℕ} {G : Type u} [Group G] [Fintype G] {A : G → ℂ}

theorem three_counts (m : ℕ) {z w : ℂ} (nz : z ≠ 1) (nw : w ≠ 1) (ne : z ≠ w)
    (X : Multiset ℂ) :
    powerCount m 1 X + powerCount m z X + powerCount m w X ≤ X.card := by
  unfold powerCount
  induction X using Multiset.induction_on with
  | empty => simp
  | cons x X ih =>
    simp only [Multiset.map_cons, Multiset.card_cons, Multiset.count_cons]
    by_cases l : x ^ m = 1
    · simp only [l, nz, nw, ite_true, ite_false]
      omega
    by_cases r : x ^ m = z
    · simp only [r, nz.symm, ne.symm, ite_true, ite_false]
      omega
    simp only [ite_eq_right (Ne.symm l), ite_eq_right (Ne.symm r)]
    split <;> omega

/-- An upper bound at all nonidentity shifts limits the total number
of agreements in the row. -/
theorem agreement_cap (hk : 0 < k) (row : IsRow k A) {c : ℕ}
    (cap : ∀ t, t ≠ 1 → powerCount m 1 (products t A) ≤ c) :
    agreements m (rowBag A) ≤ (Fintype.card G - 1) * c + Fintype.card G := by
  classical
  let f := fun t => powerCount m 1 (products t A)
  have off := sum_le_card_nsmul (univ.erase 1) f c (fun t ht => cap t (mem_erase.mp ht).1)
  rw [card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul] at off
  have base : f 1 ≤ Fintype.card G := (powerCount_le _ _ _).trans_eq (card_rowBag _)
  rw [← agreement_total hk row, ← sum_erase_add _ f (mem_univ 1)]
  exact Nat.add_le_add off base

/-- The divisibility, label and total-agreement tests together imply
that the row is in a single coset. -/
theorem high_agreements (hk : 0 < k) (least : 5 = k.minFac) (row : IsRow k A)
    (prime : (Fintype.card G).Prime) (few : (powerImage m (rowBag A)).card ≤ 3)
    (div : ∀ t, t ≠ 1 → ∀ z : ℂ, z ≠ 1 → s ∣ powerCount m z (products t A))
    (many : (Fintype.card G - 1) * (Fintype.card G - 2 * s) + Fintype.card G <
      agreements m (rowBag A)) : Confined m A := by
  by_contra varied
  apply many.not_ge
  refine agreement_cap hk row ?_
  intro t ne
  obtain ⟨z, w, nz, nw, diff, pos, pos'⟩ := two_changes hk least row prime ne few varied
  have l := Nat.le_of_dvd pos (div t ne z nz)
  have r := Nat.le_of_dvd pos' (div t ne w nw)
  have bound := three_counts m nz nw diff (products t A)
  rw [products, card_rowBag] at bound
  unfold products at l r ⊢
  omega

end ConductorDescent.SmallNorm
