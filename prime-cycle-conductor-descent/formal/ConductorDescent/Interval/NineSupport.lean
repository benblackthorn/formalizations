module

public import ConductorDescent.Interval.NineColumns

/-!
# The support counted at seven units per occupied lag

Take any pooled count dominating the given rectangle and
divisible by seven. Every lag in the support of a subrectangle
contributes at least seven to its quotient bin.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {w : G → ℕ} {S T : Finset G}

theorem read_support (n : Fintype.card G = 27) (π : G →* Three)
    (low : ∀ t, cuts S T t ≤ w t) (dv : ∀ t, 7 ∣ w t) (h : Fin 3) :
    7 * (read π S T h).2.1 ≤ ∑ t with π t = Multiplicative.ofAdd h, w t := by
  let z := Multiplicative.ofAdd h
  let E := univ.filter fun t => π t = z
  let D := E.filter fun t => 0 < w t
  have minimum (y : Three) :
      span (population π S y) (population π T (y * z)) ≤ D.card := by
    have pop (U : Finset G) (v : Three) :
        population π U v = (U.filter fun x => π x = v).card := by unfold population; congr 2
    rw [pop, pop, span]
    apply expansion n
    intro x hx u hu
    obtain ⟨l, a⟩ := mem_filter.mp hx
    obtain ⟨r, b⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [map_mul, map_inv, a, b, inv_mul_cancel_left]
    · have pos : 0 < cuts S T (x⁻¹ * u) := card_pos.mpr
        ⟨x, mem_filter.mpr ⟨l, by rwa [mul_inv_cancel_left]⟩⟩
      exact pos.trans_le (low _)
  have high : (read π S T h).2.1 ≤ D.card :=
    max_le (minimum 1) (max_le (minimum (.ofAdd 1)) (minimum (.ofAdd 2)))
  have sum : D.card * 7 ≤ ∑ t ∈ D, w t := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun t ht => Nat.le_of_dvd (mem_filter.mp ht).2 (dv t)
  rw [Nat.mul_comm]
  exact ((Nat.mul_le_mul_right 7 high).trans sum).trans
    (sum_le_sum_of_subset (show D ⊆ E from filter_subset _ _))

end ConductorDescent.Interval.Nine
