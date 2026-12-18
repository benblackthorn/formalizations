module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The smallest nonzero integral sum of squares at zero total

A nonzero integer function of sum zero has energy at least two. Equality
forces a single increase by one and a single decrease by one.
-/

public section

namespace ConductorDescent

variable {α : Type*}

private theorem opposite_signs [Fintype α] (D : α → ℤ) (hs : ∑ x, D x = 0) (hn : ∃ x, D x ≠ 0) :
    ∃ a b, 0 < D a ∧ D b < 0 := by
  obtain ⟨z, hz⟩ := hn
  have ha : ∃ a, 0 < D a := by
    by_contra! h
    exact hz ((Finset.sum_eq_zero_iff_of_nonpos (fun x _ => h x)).mp hs z (Finset.mem_univ z))
  have hb : ∃ b, D b < 0 := by
    by_contra! h
    exact hz ((Finset.sum_eq_zero_iff_of_nonneg (fun x _ => h x)).mp hs z (Finset.mem_univ z))
  exact ⟨ha.choose, hb.choose, ha.choose_spec, hb.choose_spec⟩

private theorem two_sites [DecidableEq α] (D : α → ℤ) {a b : α} (ha : 0 < D a)
    (hb : D b < 0) (x : α) :
    (if x = a then 1 else 0) + (if x = b then 1 else 0) ≤ D x ^ 2 := by
  have hab : a ≠ b := by rintro rfl; omega
  by_cases hx : x = a
  · subst x
    rw [ite_eq_left rfl, ite_eq_right hab]
    nlinarith
  by_cases hy : x = b
  · subst x
    rw [ite_eq_right hab.symm, ite_eq_left rfl]
    nlinarith
  rw [ite_eq_right hx, ite_eq_right hy, zero_add]
  exact sq_nonneg _

/-- The least possible sum of squares is two. In the equality case the
function is a difference of two singletons. -/
theorem two_jumps [Fintype α] [DecidableEq α] (D : α → ℤ) (hs : ∑ x, D x = 0) (hn : ∃ x, D x ≠ 0) :
    2 ≤ ∑ x, D x ^ 2 ∧
    ((∑ x, D x ^ 2) = 2 → ∃ a b, ∀ x,
      D x = (if x = a then 1 else 0) - (if x = b then 1 else 0)) := by
  obtain ⟨a, b, ha, hb⟩ := opposite_signs D hs hn
  have h := fun x (_ : x ∈ Finset.univ) => two_sites D ha hb x
  have htwo : (∑ x, ((if x = a then 1 else 0) + (if x = b then 1 else 0) : ℤ)) = 2 := by
    rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq', one_add_one_eq_two]
  refine ⟨htwo ▸ Finset.sum_le_sum h, ?_⟩
  intro he
  have hpoint := (Finset.sum_eq_sum_iff_of_le h).mp (htwo.trans he.symm)
  refine ⟨a, b, fun x => ?_⟩
  have hx := hpoint x (Finset.mem_univ x)
  have hab : a ≠ b := by rintro rfl; omega
  by_cases hxa : x = a
  · subst x
    rw [ite_eq_left rfl, ite_eq_right hab] at hx ⊢
    nlinarith
  by_cases hxb : x = b
  · subst x
    rw [ite_eq_right hab.symm, ite_eq_left rfl] at hx ⊢
    nlinarith
  rw [ite_eq_right hxa, ite_eq_right hxb] at hx ⊢
  nlinarith

end ConductorDescent
