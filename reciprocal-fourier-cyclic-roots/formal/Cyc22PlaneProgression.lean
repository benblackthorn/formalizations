module

public import Cyc22PlaneTripleOrders

/-! The centre and positive direction of an arithmetic progression are uniquely recovered. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- The centre and one of the two signs of a nonzero step. -/
@[expose] def progressions : Finset (F × F) := Finset.univ ×ˢ paint 0 1

/-- The unordered three-key progression at the labelled centre. -/
@[expose] def rowSet (p : F × F) : Keys :=
  {p.1 + p.2, p.1, p.1 - p.2}

/-- The progression family as a set of unordered three-key sets. -/
@[expose] def cyclic : Finset Keys := progressions.image rowSet

theorem step_sign {p : F × F} (h : p ∈ progressions) : tone p.2 = 1 := by
  have t := color.mp (Finset.mem_product.mp h).2
  rw [sub_zero] at t
  exact tone_plus t

theorem progress_cycle {b d : F} (h : (b, d) ∈ progressions) :
    CycleView (b + d) b (b - d) := by
  have t : tone d = 1 := step_sign h
  refine ⟨by rw [add_sub_cancel_left, t], by rw [sub_sub_cancel, t], ?_⟩
  have g : tone (-2) = 1 := tone_plus (by decide)
  rw [show b - d - (b + d) = -2 * d by ring, tone_mul, g, t, one_mul]

theorem centre_sum {b d : F} (h : (b, d) ∈ progressions) :
    (∑ x ∈ rowSet (b, d), x) = 3 * b := by
  obtain ⟨ab, ac, bc⟩ := cycle_sep (progress_cycle h)
  have ha : b + d ∉ ({b, b - d} : Keys) := by simp [ab, ac]
  have hb : b ∉ ({b - d} : Keys) := by simp [bc]
  change (∑ x ∈ ({b + d, b, b - d} : Keys), x) = 3 * b
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
  ring

theorem progress_injective : Set.InjOn rowSet progressions := by
  rintro ⟨x, d⟩ p ⟨y, e⟩ q h
  have eq : 3 * x = 3 * y := by rw [← centre_sum p, h, centre_sum q]
  have xy : x = y := mul_left_cancel₀ (by decide : (3 : F) ≠ 0) eq
  subst y
  have z : x + d ∈ rowSet (x, e) := by rw [← h]; exact Finset.mem_insert_self _ _
  change x + d ∈ ({x + e, x, x - e} : Keys) at z
  simp only [Finset.mem_insert, Finset.mem_singleton] at z
  have a : tone d = 1 := step_sign p
  have b : tone e = 1 := step_sign q
  rcases z with k | k | k
  · rw [add_left_cancel k]
  · have t : d = 0 := add_left_cancel (k.trans (add_zero x).symm)
    rw [t, tone_zero] at a
    omega
  · rw [sub_eq_add_neg] at k
    rw [add_left_cancel k, tone_neg, b] at a
    omega

theorem cyclic_card : cyclic.card = 55 := by
  rw [cyclic, Finset.card_image_of_injOn progress_injective, progressions,
    Finset.card_product, Finset.card_univ, ZMod.card, (paint_sizes 0 (s := 1) (Or.inl rfl)).2]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
