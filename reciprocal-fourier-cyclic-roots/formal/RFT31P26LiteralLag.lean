module

public import RFT31P26CoefficientExpansion
import Mathlib.Tactic.IntervalCases

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26Certificate

open scoped BigOperators

private theorem half_at {p : Fin 29} {b : Bool} {offset start : Nat}
    (H : actualHalf p b start = expectedHalf b offset start)
    (i : Nat) (hi : i < 13) :
    coefficients p b ((start + i : Nat) : Time) = expected b offset (start + i) := by
  have E := congrArg (fun xs : List LagCoefficients => xs[i]?) H
  change
    ((List.range 13).map (fun j => coefficients p b ((start + j : Nat) : Time)))[i]? =
    ((List.range 13).map (fun j => expected b offset (start + j)))[i]? at E
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.some.injEq] at E
  exact E

private theorem from_halves {p : Fin 29} {b : Bool} {offset : Nat}
    (H0 : actualHalf p b 0 = expectedHalf b offset 0)
    (H13 : actualHalf p b 13 = expectedHalf b offset 13) (h : Time) :
    coefficients p b h = expected b offset h.val := by
  have hh : h.val < 26 := ZMod.val_lt h
  by_cases H : h.val < 13
  · have E := half_at H0 h.val H
    rw [Nat.zero_add, ZMod.natCast_zmod_val] at E
    exact E
  · have Hle : 13 ≤ h.val := by omega
    have Hi : h.val - 13 < 13 := by omega
    have E := half_at H13 (h.val - 13) Hi
    have Hj : 13 + (h.val - 13) = h.val := by omega
    rw [Hj, ZMod.natCast_zmod_val] at E
    exact E

/-- Every literal lag in the two physical shores of input slot 16. -/
theorem coefficients17 (b : Bool) (h : Time) :
    coefficients 16 b h = expected b 0 h.val := by
  cases b
  · exact from_halves row17_A_first row17_A_last h
  · exact from_halves row17_B_first row17_B_last h

/-- Every literal lag in the two physical shores of input slot 25. The
constant term still uses the **unshifted** lag, including 0 and 13. -/
theorem coefficients26 (b : Bool) (h : Time) :
    coefficients 25 b h = expected b 13 h.val := by
  cases b
  · exact from_halves row26_A_first row26_A_last h
  · exact from_halves row26_B_first row26_B_last h

/-- Lag coefficient after an offset and the strand sign change. -/
abbrev signedBeta (b : Bool) (offset : Nat) (h : Time) : Int :=
  if b then -beta17 (h.val + offset) else beta17 (h.val + offset)

private theorem beta_shift_on_nat (n : Nat) (hn : n < 26) :
    signedBeta false 13 (n : Time) = signedBeta false 0 ((n : Time) + 13) := by
  interval_cases n <;> decide

theorem signedBeta_shift (b : Bool) (h : Time) :
    signedBeta b 13 h = signedBeta b 0 (h + 13) := by
  have H := beta_shift_on_nat h.val (ZMod.val_lt h)
  rw [ZMod.natCast_zmod_val] at H
  cases b
  · exact H
  · exact congrArg Neg.neg H

private theorem beta_odd_on_nat (n : Nat) (hn : n < 26) :
    signedBeta false 0 (-(n : Time)) = -signedBeta false 0 (n : Time) ∧
    signedBeta false 13 (-(n : Time)) = -signedBeta false 13 (n : Time) := by
  interval_cases n <;> decide

theorem signedBeta_odd (b : Bool) (h : Time) :
    signedBeta b 0 (-h) = -signedBeta b 0 h ∧
    signedBeta b 13 (-h) = -signedBeta b 13 h := by
  have H := beta_odd_on_nat h.val (ZMod.val_lt h)
  rw [ZMod.natCast_zmod_val] at H
  cases b
  · exact H
  · exact ⟨congrArg Neg.neg H.1, congrArg Neg.neg H.2⟩

/-- Constant lag coefficient, 26 at zero and minus one otherwise. -/
noncomputable abbrev lagBase (h : Time) : ℂ := if h = 0 then 26 else -1

private theorem eval_expected (b : Bool) (o : Nat) (h : Time) (ξ t : ℂ) :
    evalLag ξ t (expected b o h.val) =
      lagBase h + (signedBeta b o h : ℂ) * (t - t⁻¹) := by
  by_cases H : h = 0
  · subst h
    cases b <;> simp [evalLag, evalVector, lagBase, signedBeta] <;> ring
  · have H' : h.val ≠ 0 := fun e => H ((ZMod.val_eq_zero h).1 e)
    cases b <;> simp [evalLag, evalVector, lagBase, signedBeta, H, H'] <;> ring

theorem literalLag17 (b : Bool) (h : Time)
    {ξ t : ℂ} (hξ : IsPrimitiveRoot ξ 3) (ht : t ≠ 0) :
    (∑ j, letter 16 b ξ t (j + h) / letter 16 b ξ t j) =
      lagBase h + (signedBeta b 0 h : ℂ) * (t - t⁻¹) := by
  rw [coefficientExpansion 16 b h hξ ht (by rw [coefficients17]),
    coefficients17, eval_expected]

theorem literalLag26 (b : Bool) (h : Time)
    {ξ t : ℂ} (hξ : IsPrimitiveRoot ξ 3) (ht : t ≠ 0) :
    (∑ j, letter 25 b ξ t (j + h) / letter 25 b ξ t j) =
      lagBase h + (signedBeta b 13 h : ℂ) * (t - t⁻¹) := by
  rw [coefficientExpansion 25 b h hξ ht (by rw [coefficients26]),
    coefficients26, eval_expected]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26Certificate
