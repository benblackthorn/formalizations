module

public import ConductorDescent.Interval.NineColumns

/-!
# Columns with zero, one or two positions

The multiplicity of a fixed exponent is known before projection.
A singleton gives a unique position. A pair with position sum s
is invariant under y ↦ s − y, with multiplicities retained.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {H : Type u} [Fintype H] {f : H → ℕ}

private theorem point {n : ℕ} (add : (∑ y, f y) = n + 1) :
    ∃ (x : H) (g : H → ℕ), (∑ y, g y) = n ∧ ∀ y, f y = (if y = x then 1 else 0) + g y := by
  classical
  obtain ⟨x, _, pos⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ y, f y ≠ 0 by omega)
  let g (y : H) := f y - if y = x then 1 else 0
  have eq (y) : f y = (if y = x then 1 else 0) + g y := by
    unfold g
    by_cases e : y = x
    · rw [e, ite_eq_left rfl]
      omega
    simp [e]
  refine ⟨x, g, ?_, eq⟩
  rw [sum_congr rfl (fun y _ => eq y), sum_add_distrib, sum_ite_eq'] at add
  simp only [mem_univ, ite_true] at add
  omega

private theorem empty (zero : ∑ y, f y = 0) (x : H) : f x = 0 :=
  Nat.eq_zero_of_le_zero ((single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
    (mem_univ x)).trans zero.le)

private theorem single (add : (∑ y, f y) = 1) : ∃ x : H, ∀ y, f y = if y = x then 1 else 0 := by
  obtain ⟨x, g, eq, all⟩ := point (n := 0) add
  exact ⟨x, fun y => (all y).trans (by rw [empty eq, add_zero])⟩

/-- Location sum of all copies of a letter. -/
@[expose]
def angle (f : Nine.Three → ℕ) : Fin 3 := ∑ y, f y • y.toAdd

theorem angle_none {f : Nine.Three → ℕ} (h : (∑ y, f y) = 0) : angle f = 0 := by
  simp [angle, empty h]

theorem angle_one {f : Nine.Three → ℕ} (h : (∑ y, f y) = 1) (y : Nine.Three) :
    f y = if y.toAdd = angle f then 1 else 0 := by
  obtain ⟨x, all⟩ := single h
  have eq : angle f = x.toAdd := by
    simp only [angle, all, ite_smul, one_smul, zero_smul, sum_ite_eq',
      mem_univ, ite_true]
  simp only [eq, Multiplicative.toAdd.injective.eq_iff, all]
  split_ifs <;> rfl

theorem angle_pair {f : Nine.Three → ℕ} (h : (∑ y, f y) = 2) (y : Nine.Three) :
    f y = f (Multiplicative.ofAdd (angle f - y.toAdd)) := by
  obtain ⟨x, g, eq, all⟩ := point (n := 1) h
  obtain ⟨z, loc⟩ := single eq
  have sum : angle f = x.toAdd + z.toAdd := by
    simp only [angle, all, loc, add_smul, sum_add_distrib, ite_smul, one_smul,
      zero_smul, sum_ite_eq', mem_univ, ite_true]
  have step : ∀ u v w : Nine.Three,
      Multiplicative.ofAdd (u.toAdd + v.toAdd - w.toAdd) = u ↔ w = v := by decide
  simp only [sum, all, loc, step x z y,
    show Multiplicative.ofAdd (x.toAdd + z.toAdd - y.toAdd) = z ↔ y = x by
      rw [add_comm]; exact step z x y]
  split_ifs <;> decide

end ConductorDescent.Interval.Digits
