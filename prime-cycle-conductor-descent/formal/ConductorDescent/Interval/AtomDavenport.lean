module

public import ConductorDescent.Interval.AtomEleven
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Transporting the shift between two products at order 43

Use Cauchy–Davenport first on an intersection and then on a union.
Each application costs at most one extra moved point.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {G : Type u} [CommGroup G] [Fintype G] {A B C D U : Finset G} {d : G}

private theorem davenport (n : Fintype.card G = 43) (a : A.card = 11)
    (b : B.Nonempty) : 10 + B.card ≤ (A * B).card ∨ 43 ≤ (A * B).card := by
  have low : ((43 : ℕ) : ℕ∞) ≤ Monoid.minOrder G := by
    apply Monoid.le_minOrder.mpr
    intro x ne _
    have dvd := orderOf_dvd_card (x := x)
    rw [n] at dvd
    rw [((Nat.dvd_prime (by decide : Nat.Prime 43)).mp dvd).resolve_left
      (fun bad => ne (orderOf_eq_one_iff.mp bad))]
  have h := cauchy_davenport_minOrder_mul (card_pos.mp (by omega : 0 < A.card)) b
  rw [min_le_iff] at h
  rcases h with h | h
  · exact Or.inr (Nat.cast_le.mp (low.trans h))
  have := Nat.cast_le.mp h
  exact Or.inl (by omega)

private theorem inter (n : Fintype.card G = 43) (a : A.card = 11) (b : B.card = 11)
    (small : cross B d ≤ 4) (sub : A * B ⊆ U) :
    17 ≤ (U ∩ (U * {d})).card := by
  have low : 7 ≤ (B ∩ (B * {d})).card := by
    have := intersection B d 1
    rw [inv_one, mul_one, show B * ({1} : Finset G) = B from mul_one B,
      inter_comm] at this
    have := cross_add_overlap B d
    omega
  have contain : A * (B ∩ (B * {d})) ⊆ U ∩ (U * {d}) := by
    apply mul_inter_subset.trans
    rw [← mul_assoc]
    exact inter_subset_inter sub (mul_subset_mul_right sub)
  have := card_le_card contain
  have := davenport n a (card_pos.mp (by omega : 0 < (B ∩ (B * {d})).card))
  omega

theorem transfer (n : Fintype.card G = 43) (a : A.card = 11) (b : B.card = 11)
    (c : C.card = 11) (e : D.card = 11) (small : cross B d ≤ 4)
    (u : U.card ≤ 22) (l : A * B ⊆ U) (r : C * D ⊆ U) : cross D d ≤ 6 := by
  have i := inter n a b small l
  have j := card_union_add_card_inter U (U * {d})
  rw [card_mul_singleton] at j
  have contain : C * (D ∪ (D * {d})) ⊆ U ∪ (U * {d}) := by
    rw [mul_union, ← mul_assoc]
    exact union_subset_union r (mul_subset_mul_right r)
  have := card_le_card contain
  have := davenport n c ((card_pos.mp (by omega : 0 < D.card)).mono
    (subset_union_left (s₂ := D * {d})))
  have eq := card_union_add_card_inter D (D * {d})
  have ov := intersection D d 1
  rw [inv_one, mul_one, show D * ({1} : Finset G) = D from mul_one D, inter_comm] at ov
  rw [card_mul_singleton, ov] at eq
  have := cross_add_overlap D d
  omega

end ConductorDescent.Interval.Atom
