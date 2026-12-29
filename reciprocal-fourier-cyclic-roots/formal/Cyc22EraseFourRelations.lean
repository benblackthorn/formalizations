module

import RFT41C14Select
public import Cyc22EraseFourDirections

public section

open RF.T41.Fourteen.Newton renaming opp → other

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi

/-- A column relation on V that kills all A and one extra literal row. -/
structure Extra (q : ℂ) (A V : Finset G) (i : G) (f : G → ℂ) : Prop where
  absent : i ∉ A
  active : ∃ j, f j ≠ 0
  off : ∀ j, j ∉ V → f j = 0
  vanishes : ∀ a ∈ A, atRow q f a = 0
  extra : atRow q f i = 0

/-- A row relation on A that kills all V and is zero on an actual row of A. -/
structure Drop (q : ℂ) (A V : Finset G) (i : G) (f : G → ℂ) : Prop where
  present : i ∈ A
  active : ∃ j, f j ≠ 0
  off : ∀ j, j ∉ A → f j = 0
  vanishes : ∀ t ∈ V, atRow q f t = 0
  drop : f i = 0

variable {q : ℂ} {w : MapKey} {p : LayerPair} {z : Line}

theorem extra_row (hq : IsPrimitiveRoot q 22) (r k : Bool) (h : PairData q w p z) :
    Extra q (wider r true w) (put k p) (Split.tag (!r) (aff w 1))
      (columns q r k w (backX q w z) (amplified z)) := by
  constructor
  · rw [wide_short]
    decide
  · obtain ⟨u, _, hu⟩ := h.active
    have nz : val q (-(fld w.1 * fld u)) ≠ 0 := by
      intro e
      have one := val_cancel hq (fld w.1 * fld u)
      rw [e, zero_mul] at one
      exact zero_ne_one one
    refine ⟨Split.tag (!k) u, ?_⟩
    erw [columns_read, ite_eq_right (other k), amplified, hu, mul_one]
    exact mul_ne_zero (mul_ne_zero (sign_ne r (!k)) nz) (by norm_num)
  · intro j hj
    rcases positions k j with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have missing : t ∈ p.1 := by
        by_contra out
        exact hj ((long_at _ _ _).mpr out)
      erw [columns_read, ite_eq_left rfl, h.missing t missing, mul_zero]
    · have outside : t ∉ p.2 := fun ht => hj ((short_at _ _ _).mpr ht)
      erw [columns_read, ite_eq_right (other k), amplified, h.off t outside, mul_zero, mul_zero]
  · intro a ha
    rcases mapped_positions w r a with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · erw [columns_at hq, ite_eq_left rfl]
      exact plus_long hq h x ((wide_long _ _ _ _).mp ha)
    · have b := (wide_short r true w x).mp ha
      erw [columns_at hq, ite_eq_right (other r), plus_short hq h x (Or.inl b), mul_zero]
  · erw [columns_at hq, ite_eq_right (other r), plus_short hq h 1 (Or.inr rfl), mul_zero]

theorem deleted_row (hq : IsPrimitiveRoot q 22) (r k : Bool) (h : PairData q w p z) :
    Drop q (wider r false w) (put k p.swap) (Split.tag r (aff w 0))
      (rows r k w (leftLong q w z) (leftShort q w z)) := by
  constructor
  · rw [wide_long]
    decide
  · obtain ⟨t, a | b⟩ := left_nonzero hq h
    · refine ⟨Split.tag r (aff w t), ?_⟩
      erw [rows_read, ite_eq_left rfl]
      exact mul_ne_zero (sign_ne r k) a
    · refine ⟨Split.tag (!r) (aff w t), ?_⟩
      erw [rows_read, ite_eq_right (other r)]
      exact mul_ne_zero (sign_ne (!r) k) b
  · intro i hi
    rcases mapped_positions w r i with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · have missing : x ∈ (row false).1 := by
        by_contra out
        exact hi ((wide_long _ _ _ _).mpr out)
      erw [rows_read, ite_eq_left rfl, minus_long h x (Or.inl missing), mul_zero]
    · have outside : x ∉ (row false).2 := fun hx => hi ((wide_short _ _ _ _).mpr hx)
      erw [rows_read, ite_eq_right (other r), minus_short h x outside, mul_zero]
  · intro t ht
    rcases positions k t with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have a : i ∉ p.2 := (long_at k p.swap i).mp ht
      erw [rows_at hq, ite_eq_left rfl, left_sum hq, h.off i a]
      ring
    · have a : i ∈ p.1 := (short_at k p.swap i).mp ht
      erw [rows_at hq, ite_eq_right (other k), left_diff hq, h.missing i a]
      ring
  · erw [rows_read, ite_eq_left rfl, minus_long h 0 (Or.inr rfl), mul_zero]

theorem on_pair (hq : IsPrimitiveRoot q 22) (r k : Bool) (w g : MapKey) (j : Fin 14) :
    let z := vector g.1 (shift g (pick j))
    Extra q (wider r true w) (narrower k true g j) (Split.tag (!r) (aff w 1))
      (columns q r k w (backX q w z) (amplified z)) ∧
    Drop q (wider r false w) (narrower k false g j) (Split.tag r w.1)
      (rows r k w (leftLong q w z) (leftShort q w z)) := by
  have d := deleted_row hq r k (paired hq w g j)
  rw [aff_zero] at d
  exact ⟨extra_row hq r k (paired hq w g j), d⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
end
