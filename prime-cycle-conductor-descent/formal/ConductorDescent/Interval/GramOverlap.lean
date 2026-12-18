module

import ConductorDescent.Interval.GramKernel
public import ConductorDescent.Interval.GramComponents
import ConductorDescent.Interval.GramCosets
import ConductorDescent.Interval.GramEnergy
import ConductorDescent.Interval.GramFactors

/-!
# Degree factorization for an overlap matrix

Apply the connected integral Gram theorem to one subgroup. The
centering estimate supplies positivity and the implication from
zero norm to zero transversal weight.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {S T : Finset G}
  {p R : ℕ} {k : ℤ} {f : G → ℤ}

/-- The connected integral data on the component of the identity. -/
theorem overlap_data (hp : 0 < p) (hr : 4 < R)
    (diag : f 1 = 2) (off : ∀ t, t ≠ 1 → f t = 0 ∨ f t = 1)
    (sym : ∀ t, f t⁻¹ = f t) (row : ∑ t, f t = R)
    (eq : ∀ t, (p : ℤ) * f t = k + (cuts S S t : ℤ) + cuts T T t)
    (cop : S.card.Coprime (Fintype.card G)) :
    ∃ A : Data (component f), A.R = R := by
  let κ := fun i : component f => i.val
  let A : Data (component f) := {
    B := form κ f
    R := R
    v := weight (component f) S
    high := hr
    symm := form_symmetric κ sym
    pos := positive hp eq row κ
    diag := by
      intro i
      rw [form_atom, inv_mul_cancel, diag]
    off := by
      intro i j ne
      rw [form_atom]
      exact off _ (fun e => ne (Subtype.ext (inv_mul_eq_one.mp e)))
    row := by
      intro i
      simp only [form_atom]
      exact (component_sum _ i).trans row
    conn := by
      simp only [form_atom]
      exact connected_component sym
    kills := fun x hx => weight_kills _ S x (vanishing_columns hp (by omega) eq row κ x hx)
    cop := by
      rw [weight_sum]
      exact Nat.Coprime.of_dvd_left (component_card _) cop.symm }
  exact ⟨A, rfl⟩

/-- Factorization for a translation-invariant Gram matrix from two supports. -/
theorem overlap_factors (hp : 0 < p) (hr : 4 < R)
    (diag : f 1 = 2) (off : ∀ t, t ≠ 1 → f t = 0 ∨ f t = 1)
    (sym : ∀ t, f t⁻¹ = f t) (row : ∑ t, f t = R)
    (eq : ∀ t, (p : ℤ) * f t = k + (cuts S S t : ℤ) + cuts T T t)
    (cop : S.card.Coprime (Fintype.card G)) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a + b = R ∧ a.Coprime b ∧ a * b ∣ Fintype.card G := by
  obtain ⟨A, rfl⟩ := overlap_data hp hr diag off sym row eq cop
  obtain ⟨a, b, pos, order, add, co, dv⟩ := A.factors
  exact ⟨a, b, pos, order, add, co, dv.trans (component_card _)⟩

end ConductorDescent.Interval.Gram
