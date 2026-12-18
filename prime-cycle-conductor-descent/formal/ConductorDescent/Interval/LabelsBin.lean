module

public import ConductorDescent.Interval.LabelsMass
import ConductorDescent.Interval.Normalization
import ConductorDescent.Interval.Parameters

/-!
# Multiplicity at a prescribed product

The number of terms in any power class is the cycle length times
the multiplicity at any one root of that power.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {p j : ℕ} {I : Type u} [Fintype I] {F : I → ℂ}

private theorem one_phase [Fintype (Phase p)] (hp : 0 < p) {c : ℂ} (nc : c ≠ 0)
    (z : ℂ) :
    (∑ w : Phase p, if (c * w.val) ^ p = z ^ p then 1 else 0) =
      p * ∑ w : Phase p, if c * w.val = z then 1 else 0 := by
  have power (w : Phase p) : (c * w.val) ^ p = c ^ p := by rw [mul_pow, w.2, mul_one]
  simp only [power, sum_const, card_univ, phase_card hp, smul_eq_mul]
  by_cases hit : c ^ p = z ^ p
  · let u : Phase p := ⟨z / c, by
      change (z / c) ^ p = 1
      rw [div_pow, hit.symm, div_self (pow_ne_zero _ nc)]⟩
    have eq (w : Phase p) : c * w.val = z ↔ w = u := by
      rw [Subtype.ext_iff]
      change _ ↔ w.val = z / c
      rw [eq_div_iff nc, mul_comm]
    simp [hit, eq]
  have miss (w : Phase p) : c * w.val ≠ z := by
    intro h
    apply hit
    rw [← h, power]
  simp [hit, miss]

/-- Equal multiplicities of all p-rotations in a partition into p-cycles. -/
theorem full_bin (hp : 0 < p) (h : SplitsIntoCycles j p F) (z : ℂ) :
    (univ.filter fun i => F i ^ p = z ^ p).card = p * (univ.filter fun i => F i = z).card := by
  let : Fintype (Phase p) := (Set.finite_of_encard_eq_coe (encard_roots hp)).fintype
  obtain ⟨c, norm, e, rep⟩ := h
  rw [card_filter, card_filter, ← e.sum_comp, ← e.sum_comp (fun i =>
    if F i = z then (1 : ℕ) else 0), Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [rep]
  exact one_phase hp (unit_ne_zero (norm i)) z

theorem same_count (hp : 0 < p) (h : SplitsIntoCycles j p F) {z w : ℂ}
    (same : z ^ p = w ^ p) :
    (univ.filter fun i => F i = z).card = (univ.filter fun i => F i = w).card := by
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [← full_bin hp h, ← full_bin hp h, same]

end ConductorDescent.Interval.Labels
