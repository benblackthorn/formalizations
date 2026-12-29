module

public import BHP7DigitInput
public import BHOcticDigits

public section

/-! The six-by-six exponent display only. The root is any primitive
eighth root. Neither ranks nor a named statement are assumed here. -/
noncomputable section
open Butson.FourierLetter Butson.SheetMeasure
namespace Butson.EightGap.Spin.Digits.Six

export BHP7Quadratic (line)

/-- Number of occurrences of the chosen exponent among six entries. -/
private def count (d : Fin 6 → ZMod 8) (t : ZMod 8) : ℕ :=
  ∑ j : Fin 6, if d j = t then 1 else 0

/-- Opposite residues occur equally often among the differences of two distinct rows. -/
private def Opposed (A : Table) : Prop :=
  ∀ i k : Fin 6, i ≠ k → ∀ t : ZMod 8,
    count (fun j => A i j + (-A k j)) t =
      count (fun j => A i j + (-A k j)) (t + 4)

private theorem row_pairs : Opposed table := by
  unfold Opposed
  decide

private theorem col_pairs : Opposed (fun i j => table j i) := by
  unfold Opposed
  decide

variable {z : ℂ}

private theorem cancel_pairs (hz : IsPrimitiveRoot z 8) (d : Fin 6 → ZMod 8)
    (h : ∀ t, count d t = count d (t + 4)) : (∑ j, tone z (d j)) = 0 := by
  let ι := algebraMap ℕ ℂ
  have collect : (∑ t, ι (count d t) * tone z t) = ∑ j, tone z (d j) := by
    simp only [count, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single_of_mem (d j) (Finset.mem_univ _)]
    · rw [ite_eq_left rfl, map_one, one_mul]
    · intro t _ ne
      rw [ite_eq_right (Ne.symm ne), map_zero, zero_mul]
  let rot : ZMod 8 ≃ ZMod 8 :=
    { toFun := fun t => t + 4
      invFun := fun t => t - 4
      left_inv := fun t => by simp
      right_inv := fun t => by simp }
  have turn : (∑ t, ι (count d t) * tone z t) * tone z (4 : ZMod 8) =
      ∑ t, ι (count d t) * tone z t := by
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv rot _ _ ?_
    intro t
    change ι (count d t) * tone z t * tone z (4 : ZMod 8) =
      ι (count d (t + 4)) * tone z (t + 4)
    rw [mul_assoc, ← tone_add hz, h t]
  rw [collect] at turn
  by_contra ne
  have bad := mul_left_cancel₀ ne (turn.trans (mul_one _).symm)
  rw [tone, show (4 : ZMod 8).val = 4 by decide] at bad
  exact (by decide : ¬ 8 ∣ 4) ((hz.pow_eq_one_iff_dvd 4).mp bad)

private theorem vanish (hz : IsPrimitiveRoot z 8) (A : Table) (h : Opposed A) :
    Vanish A := by
  intro i k ne n
  let d := fun j => A i j + (-A k j)
  have total : (∑ j : Fin 6, z ^ (d j).val * Cyclo.intoC 1) = 0 := by
    simp only [map_one, mul_one]
    exact cancel_pairs hz d (h i k ne)
  have slots := (Cyclo.rational_slots hz (fun j => (d j).val) (fun _ => 1)).mp total
  simpa only [d, mul_one] using slots n

theorem rows (hz : IsPrimitiveRoot z 8) : Vanish table :=
  vanish hz table row_pairs

theorem cols (hz : IsPrimitiveRoot z 8) : Vanish (fun i j => table j i) :=
  vanish hz _ col_pairs

theorem primitive_digit :
    (digit table (0,0) (2,3)).val = 7 ∧ Nat.Coprime (digit table (0,0) (2,3)).val 8 := by
  decide

theorem physical (hz : IsPrimitiveRoot z 8) : Core (input table z) :=
  core hz table (rows hz) (cols hz) (0,0) (2,3) primitive_digit.2

end Butson.EightGap.Spin.Digits.Six
end
