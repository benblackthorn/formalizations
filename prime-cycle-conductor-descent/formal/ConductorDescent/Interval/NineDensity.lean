module

public import ConductorDescent.Interval.NineColumns

/-!
# The lower bound on each lag in a quotient bin

At a specified lag, opposite fibre populations count two
subsets of the same nine-element fibre. Every excess above
nine contributes to the rectangle.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {π : G →* Three}

theorem size (n : Fintype.card G = 27) (onto : Function.Surjective π) (y : Three) :
    (univ.filter fun t => π t = y).card = 9 := by
  have order := card_quotient onto
  rw [Fintype.card_multiplicative, Fintype.card_fin] at order
  have eq : population π univ y = 9 := (population_equal onto y).trans (by omega)
  refine Eq.trans ?_ eq
  rw [population]
  congr 2

private theorem excess (n : Fintype.card G = 27) (onto : Function.Surjective π)
    (S T : Finset G) (t : G) (y : Three) :
    population π S y + population π T (y * π t) ≤ 9 + cuts S T t := by
  let X := S.filter fun x => π x = y
  let Y := (T.filter fun z => π z = y * π t).image (fun z => z * t⁻¹)
  have sx : X.card = population π S y := by unfold X population; congr 2
  have sy : Y.card = population π T (y * π t) := by
    unfold Y population
    rw [card_image_of_injective _ (fun _ _ e => mul_right_cancel e)]
    congr 2
  have few : (X ∪ Y).card ≤ 9 := by
    refine (card_le_card ?_).trans (size n onto y).le
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with h | h
    · exact (mem_filter.mp h).2
    obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    rw [map_mul, map_inv, (mem_filter.mp hz).2, mul_inv_cancel_right]
  have cross : (X ∩ Y).card ≤ cuts S T t := by
    apply card_le_card
    intro x hx
    obtain ⟨l, r⟩ := mem_inter.mp hx
    refine mem_filter.mpr ⟨(mem_filter.mp l).1, ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp r
    rw [inv_mul_cancel_right]
    exact (mem_filter.mp hz).1
  rw [← sx, ← sy, ← card_union_add_card_inter]
  exact Nat.add_le_add few cross

theorem read_excess (n : Fintype.card G = 27) (onto : Function.Surjective π)
    (S T : Finset G) (h : Fin 3) (t : G) (ht : π t = Multiplicative.ofAdd h) :
    (read π S T h).2.2 ≤ 9 + cuts S T t := by
  have step (y : Three) := excess n onto S T t y
  rw [ht] at step
  exact max_le (step 1) (max_le (step (.ofAdd 1)) (step (.ofAdd 2)))

end ConductorDescent.Interval.Nine
