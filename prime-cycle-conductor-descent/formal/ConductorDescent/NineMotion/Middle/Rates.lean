module

public import ConductorDescent.NineMotion.Middle.Digits

/-!
# The coefficients of the interval bound

The constant is signed and the multipliers unsigned. In
particular the multiplier signs need no side conditions on
the source of the proposed data.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Panel

open Lanes Search Pentagon.Binary Finset OddCatalog

variable {z : Packet} {r i j : ℕ}

/-- Unsigned multiplier j in row r of the packet. -/
@[expose] def force (z : Packet) (r j : ℕ) : ℤ :=
  piece (weights z j).1 (r*width+(weights z j).2) 9

/-- Signed constant in row r after removing its offset. -/
@[expose] def bias (z : Packet) (r : ℕ) : ℤ :=
  (piece z.2.2.2.2.2.1 (r*width+18) 26 : ℤ) - 2^25

/-- Signed coefficient of coordinate i in the bound for row r. -/
@[expose] def price (z : Packet) (r i : ℕ) : ℤ :=
  rate (force z r) i - bias z r

theorem force_bound (z : Packet) (r j : ℕ) : 0 ≤ force z r j ∧ force z r j < 512 := by
  have := piece_lt (weights z j).1 (r*width+(weights z j).2) 9
  unfold force
  omega

theorem bias_bound (z : Packet) (r : ℕ) : -34000000 ≤ bias z r ∧ bias z r ≤ 34000000 := by
  have := piece_lt z.2.2.2.2.2.1 (r*width+18) 26
  unfold bias
  omega

theorem price_bound (z : Packet) (r : ℕ) (hi : i < 14) :
    -76000000 ≤ price z r i ∧ price z r i ≤ 76000000 := by
  have he : ∀ j k : Fin 14, |sym (lag j) k| ≤ 4096 := by decide +kernel
  have hr : -42000000 ≤ rate (force z r) i ∧ rate (force z r) i ≤ 42000000 := by
    refine full14 (a := -3000000) (b := 3000000) fun j hj => ?_
    have hf := force_bound z r j
    have hx := mul_le_mul (le_of_lt hf.2) (he ⟨j,hj⟩ ⟨i,hi⟩) (abs_nonneg _) (by decide)
    rw [← abs_of_nonneg hf.1,← abs_mul,abs_le] at hx
    dsimp only at hx
    omega
  have := bias_bound z r
  rw [price]
  omega

theorem factor_word (z : Packet) (j : ℕ) :
    (factor z j : ℤ) = word (rows z) width (fun r => force z r j) := by
  rw [factor,small_eq]
  exact cut_word (by decide) _ _ (by decide)

theorem level_word (z : Packet) :
    level z = word (rows z) width (bias z) := by
  rw [level,cut_word (by decide) _ _ (by decide),stripe_word _ (by decide),times,minus]
  simp only [mul_one]
  rfl

theorem price_word (z : Packet) (i : ℕ) :
    rateColumn z i = word (rows z) width (fun r => price z r i) := by
  rw [rateColumn,small_eq,addUp_sum,level_word]
  simp only [factor_word,times,Lanes.total,minus]
  apply word_congr
  intro r _
  rw [price,rate]
  exact congrArg (· - bias z r) (sum_congr rfl fun _ _ => mul_comm _ _)

theorem price_fits (z : Packet) (hi : i < 14) :
    room (rows z) width (fun r => price z r i) := by
  intro r _
  have := price_bound z r hi
  unfold width
  dsimp
  omega

theorem free_word (z : Packet) :
    freeCost z = word (rows z) width (fun r => constant (bias z r)) := by
  have he : room (rows z) width (bias z) := by
    intro i _
    have := bias_bound z i
    unfold width
    omega
  rw [freeCost,level_word,gated_word (by decide) he (sign_word (by decide) he),times,times,plus]
  apply word_congr
  intro r _
  simp only [constant,decide_eq_true_eq]
  split <;> omega

end ConductorDescent.NineMotion.Middle.Panel
