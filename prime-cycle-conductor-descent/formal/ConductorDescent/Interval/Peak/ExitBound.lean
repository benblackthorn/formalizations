module

public import ConductorDescent.Interval.Peak.LocalMoment

/-!
# An upper bound from the rare large overlaps
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Exit

variable {S T : Finset G}

private theorem row (c : Census p S T) (H : Finset G) (u : G) (hu : u ∈ H) :
    (∑ v ∈ H, (cuts S S (u⁻¹*v) + cuts T T (u⁻¹*v))) ≤ H.card*(2*p)+4*p := by
  let R := lags S T p
  let f := fun v => if u⁻¹*v ∈ R then p else 0
  have point (v : G) :
      cuts S S (u⁻¹*v) + cuts T T (u⁻¹*v) ≤ 2*p + (if v = u then 2*p else 0) + f v := by
    have a := cross_add_overlap S (u⁻¹*v)
    have b := cross_add_overlap T (u⁻¹*v)
    rw [c.a] at a
    rw [c.b] at b
    by_cases e : v = u
    · rw [ite_eq_left e]
      omega
    have ne : u⁻¹*v ≠ 1 := fun h => e (inv_mul_eq_one.mp h).symm
    have vals := crossing_three c.n c.a c.b c.dv _ ne
    simp only [f,R,mem_lags]
    split_ifs <;> omega
  have rare : (∑ v ∈ H, f v) ≤ 2*p := by
    have sub : (H.filter (fun v => u⁻¹*v ∈ R)).image (u⁻¹ * ·) ⊆ R :=
      image_subset_iff.mpr (fun _ h => (mem_filter.mp h).2)
    have h := card_le_card sub
    rw [card_image_of_injective _ (fun _ _ e => mul_left_cancel e)] at h
    dsimp only [f]
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right p (h.trans c.sparse)
  have le := sum_le_sum (s := H) (fun v _ => point v)
  conv_rhs at le => rw [sum_add_distrib,sum_add_distrib,sum_ite_eq_of_mem' _ _ _ hu,
    sum_const,smul_eq_mul]
  omega

theorem Census.upper (c : Census p S T) (H : Finset G) :
    (∑ x, visits S H x ^ 2) + (∑ x, visits T H x ^ 2) ≤ H.card*(H.card*(2*p)+4*p) := by
  have le := sum_le_sum (s := H) (row c H)
  rw [sum_const,smul_eq_mul] at le
  rw [second,second,← sum_add_distrib]
  simpa only [← sum_add_distrib] using le

end Exit

end ConductorDescent.Interval.Peak
