module

public import BHP7Octic

public section

/-! Ordered coefficient rows on the original cells. The second row
index is a degree, not a primitive-unit label. -/

open Polynomial
open Butson.SheetMeasure
namespace Butson.EightGap.Spin.Octic

/-- Read the coefficient at the given degree, returning zero beyond degree three. -/
@[expose] def coord (x : Octic) : ℕ → ℤ
  | 0 => x.n0
  | 1 => x.n1
  | 2 => x.n2
  | 3 => x.n3
  | _ => 0

theorem totient_eight : Nat.totient 8 = 4 := by decide

/-- Identify the four power-basis indices with the degrees below the totient of eight. -/
@[expose] def degrees : Fin 4 ≃ Fin (Nat.totient 8) where
  toFun n := ⟨n.val, by rw [totient_eight]; exact n.isLt⟩
  invFun n := ⟨n.val, (congrArg (fun k => n.val < k) totient_eight).mp n.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Integer entry of the stacked power-basis equations. -/
@[expose] def joint (A : Digits.Table) (b : Bool) (r : Slot) (q : Cell) : ℤ :=
  coord (entry A b r.1 q) r.2.val

/-- Polynomial over the rationals carrying the four eighth-root power-basis coefficients. -/
private noncomputable def poly (x : Octic) : ℚ[X] :=
  C (x.n0 : ℚ) + (C (x.n1 : ℚ) + (C (x.n2 : ℚ) + C (x.n3 : ℚ) * X) * X) * X

private theorem read_poly (x : Octic) (n : ℕ) :
    (poly x).coeff n = (coord x n : ℚ) := by
  have shift_coeff (a : ℚ) (P : ℚ[X]) (k : ℕ) :
      (C a + P * X).coeff (k+1) = P.coeff k := by simp
  unfold poly
  cases n with
  | zero => simp [coord]
  | succ n =>
    rw [shift_coeff]
    cases n with
    | zero => simp [coord]
    | succ n =>
      rw [shift_coeff]
      cases n with
      | zero => simp [coord]
      | succ n =>
        rw [shift_coeff]
        cases n with
        | zero => simp [coord]
        | succ n => rw [Polynomial.coeff_C_succ]; simp [coord]

variable {z : ℂ}

private theorem identify (hz : IsPrimitiveRoot z 8)
    {x : Octic} {e : ℕ} {w : ℚ} (he : Octic.eval z x = z^e * Cyclo.intoC w) :
    poly x = C w * Cyclo.piece 8 e := by
  apply sub_eq_zero.mp
  apply Cyclo.rat_zero hz
  · apply (degree_lt_iff_coeff_zero _ _).mpr
    intro n hn
    have low := (degree_lt_iff_coeff_zero _ _).mp (Cyclo.piece_degree 8 e) n hn
    have above : Nat.totient 8 ≤ n := by simpa using hn
    rw [totient_eight] at above
    have zero : (poly x).coeff n = 0 := by
      rw [read_poly]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le above
      rw [Nat.add_comm 4 k]
      exact Int.cast_zero
    simp [zero, coeff_C_mul, low]
  · have val : ((poly x).map Cyclo.intoC).eval z = Octic.eval z x := by
      simp [poly, Octic.eval, Cyclo.intoC]
      ring
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub, Polynomial.eval_mul,
      Cyclo.piece_eval hz, val, he]
    simp [mul_comm]

theorem joint_entry (hz : IsPrimitiveRoot z 8)
    (A : Digits.Table) (b : Bool) (r : Slot) (q : Cell) :
    (joint A b r q : ℚ) = Digits.jointRows A b r q := by
  have h : Octic.eval z (entry A b r.1 q) =
      z ^ (Digits.digit A r.1 q).val * Cyclo.intoC (weight ℚ b r.1 q) := by
    rw [entry, Octic.eval_mul (fourth hz), eval_monomial (fourth hz), eval_integer,
      cast_weight Cyclo.intoC]
    by_cases he : q = r.1 <;> cases b <;> norm_num [signed, weight, sign, he]
  change (coord (entry A b r.1 q) r.2.val : ℚ) =
    (Cyclo.piece 8 (Digits.digit A r.1 q).val).coeff r.2.val * weight ℚ b r.1 q
  rw [← read_poly, identify hz h, coeff_C_mul, mul_comm]

end Butson.EightGap.Spin.Octic
