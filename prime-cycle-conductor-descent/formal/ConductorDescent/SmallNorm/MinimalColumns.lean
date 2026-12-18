module

public import ConductorDescent.SmallNorm.Deficit

/-!
# Columns of a minimal vanishing sum

A vanishing part of a column uses the whole list, unless the part
is empty. Therefore a minimal sum descends to any nonempty vanishing
column. If all column sums are nonzero then every column is free of
vanishing parts.
-/

public section

namespace ConductorDescent.SmallNorm

variable {r : ℕ} {X : Multiset ℂ} {η : ℂ} {F : Fin r → Multiset ℂ}

/-- A vanishing list with no proper nonempty vanishing part. -/
structure MinimalVanish (X : Multiset ℂ) : Prop where
  zero : X.sum = 0
  minimal : ∀ Z ≤ X, Z.sum = 0 → Z = 0 ∨ Z = X

/-- Length at most forty, with either length thirty-five or a repeated letter. -/
@[expose]
def MinimalWindow (X : Multiset ℂ) : Prop :=
  X.card ≤ 40 ∧ (X.card = 35 ∨ ¬ X.Nodup)

namespace MinimalVanish

variable (h : MinimalVanish X) (form : X = columns η F)

include h form

private theorem column_part (i : Fin r) {Z : Multiset ℂ} (le : Z ≤ F i)
    (sum : Z.sum = 0) (ne : Z ≠ 0) : (Z.map fun z => η ^ i.val * z) = X :=
  (h.minimal _ ((Multiset.map_le_map le).trans (column_le form i))
    (by rw [scale_sum, sum, mul_zero])).resolve_left fun e => ne (Multiset.map_eq_zero.mp e)

theorem column_free (nz : η ≠ 0) (i : Fin r) (sum : (F i).sum ≠ 0) : ZeroFree (F i) := by
  intro Z le zero
  by_contra ne
  have eq := h.column_part form i le zero ne
  have big := (Multiset.map_le_map le : Z.map (fun z => η ^ i.val * z) ≤ _)
  rw [eq] at big
  have all := le_antisymm (column_le form i) big
  apply mul_ne_zero (pow_ne_zero i.val nz) sum
  rw [← scale_sum, all, h.zero]

theorem descend (size : MinimalWindow X) (nz : η ≠ 0) (i : Fin r)
    (sum : (F i).sum = 0) (ne : F i ≠ 0) : MinimalVanish (F i) ∧ MinimalWindow (F i) := by
  have eq := h.column_part form i le_rfl sum ne
  refine ⟨⟨sum, ?_⟩, ?_⟩
  · intro Z le zero
    by_cases nil : Z = 0
    · exact .inl nil
    have same := congrArg Multiset.card ((h.column_part form i le zero nil).trans eq.symm)
    rw [Multiset.card_map, Multiset.card_map] at same
    exact .inr (Multiset.eq_of_le_of_card_le le same.ge)
  unfold MinimalWindow at size
  rw [← eq, Multiset.card_map, Multiset.nodup_map_iff_of_injective
    (mul_right_injective₀ (pow_ne_zero _ nz))] at size
  exact size

end MinimalVanish

end ConductorDescent.SmallNorm
