module

public import ConductorDescent.Further.Matrix.Classify
public import ConductorDescent.Further.Matrix.Solve

/-!
# Returning from integer vectors to comparison values

Extend a vector by the fixed zeros of the two rows. In the other
direction discard the two marks, whose coefficients vanish.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {l n : ℕ}


/-- Collect the two rows of slot values into one vector after omitting their marks. -/
@[expose]
def columns (x : Bool → Fin (l+1) → ℤ) : Slots l → ℤ :=
  Sum.elim (x false ∘ Fin.succ) (x true ∘ Fin.succ)

/-- Restore the two row vectors from the column vector by inserting a zero at each mark. -/
@[expose]
def restore (v : Slots l → ℤ) (b : Bool) : Fin (l+1) → ℤ :=
  Fin.cases 0 (if b then v ∘ Sum.inr else v ∘ Sum.inl)

theorem restored_zero (v : Slots l → ℤ) (b : Bool) : restore v b 0 = 0 := by
  simp [restore]

theorem restored_columns (v : Slots l → ℤ) : columns (restore v) = v := by
  funext i
  cases i <;> simp [columns, restore]

theorem both_parts (M : Comparisons (l+1) n) (j : Fin n) (x y : Fin l → ℤ) :
    row M j ⬝ᵥ Sum.elim x y = part M false j ⬝ᵥ x + part M true j ⬝ᵥ y := by
  simp [dotProduct, row, Fintype.sum_sum_type]

private theorem side_value (x : Bool → Fin (l+1) → ℤ) (mark : ∀ b, x b 0 = 0)
    (e : Incidence (l+1)) :
    side false e ⬝ᵥ (x false ∘ Fin.succ) + side true e ⬝ᵥ (x true ∘ Fin.succ) =
      incidenceValue x e := by
  obtain ⟨b, i, j⟩ := e
  cases b <;> simp [side, sub_dotProduct, incidenceValue, coefficient_dot _ (mark _)]

theorem original (M : Comparisons (l+1) n) (j : Fin n) (x : Bool → Fin (l+1) → ℤ)
    (mark : ∀ b, x b 0 = 0) :
    row M j ⬝ᵥ columns x = incidenceValue x (M j).1 - incidenceValue x (M j).2 := by
  rw [columns, both_parts, part, part, sub_dotProduct, sub_dotProduct,
    ← side_value x mark, ← side_value x mark]
  omega

theorem annihilates {M : Comparisons (l+1) n} {d : ℕ}
    (h : Clears (row M) d) : KillsComparisonTorsion M d := by
  rintro y ⟨a, ha, x, mark, eq⟩
  have val (j : Fin n) : row M j ⬝ᵥ columns x = a * y j :=
    (original M j x mark).trans (eq j)
  obtain ⟨v, hv⟩ := h (columns x) a (fun j => ⟨y j, val j⟩)
  refine ⟨restore v, restored_zero v, fun j => ?_⟩
  rw [← original M j _ (restored_zero v), restored_columns]
  apply mul_left_cancel₀ (show (a : ℤ) ≠ 0 by omega)
  rw [hv, val, mul_left_comm]

end ConductorDescent.Further.Minors
