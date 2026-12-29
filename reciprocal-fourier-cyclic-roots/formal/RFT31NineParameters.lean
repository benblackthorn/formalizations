module

public import RFT31NinePartitionStatements

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

theorem invertible_iff {n : ℕ} [NeZero n] (x : ZMod n) :
    IsUnit x ↔ x.val.Coprime n := by
  simpa only [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime x.val n

theorem exponents (a : Phase) : IsUnit a ↔ ∃ u, exponent u = a := by
  rw [invertible_iff]
  have h : ∀ j : Fin 9, j.val.Coprime 9 ↔ ∃ u, exponent u = (j.val : Phase) := by
    decide
  simpa only [ZMod.natCast_zmod_val] using h ⟨a.val, a.val_lt⟩

theorem exponents_distinct : Function.Injective exponent := by
  have h : ∀ i j : Fin 6, exponent i = exponent j → i = j := by decide
  intro i j
  exact h i j

/-- Odd time step twice the index plus one. -/
abbrev direction (u : Fin 6) : Time := ((2 * u.val + 1 : ℕ) : Time)

theorem half_time (t : Time) (ht : IsUnit t) :
    ∃ u : Fin 6, t = direction u ∨ t = -direction u := by
  have h : ∀ j : Fin 26, j.val.Coprime 26 →
      ∃ u, (j.val : Time) = direction u ∨ (j.val : Time) = -direction u := by decide
  have hh := h ⟨t.val, t.val_lt⟩ ((invertible_iff t).mp ht)
  simpa only [ZMod.natCast_zmod_val] using hh

theorem hit (i : Index) : index (firstInput i) = i := by
  fin_cases i <;> rfl

theorem circle_range (p : Fin 29) (u : Fin 6) :
    32 ≤ (circleIndex p u).val ∧ (circleIndex p u).val < 48 := by
  fin_cases p <;> fin_cases u <;> decide

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
