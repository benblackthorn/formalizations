module

public import ConductorDescent.Interval.SpectrumCharacter
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# A pair on ten sites over the 143rd roots

Restrict an additive character of the field of eleven elements to the
nonzero elements. Take the same row twice and enlarge the alphabet.
-/

public section

namespace ConductorDescent.Examples

open Boundary ConductorDescent.Interval Spectrum

/-- An additive character evaluated on the multiplicative group. -/
@[expose]
noncomputable def residues (p : ℕ) : (ZMod p)ˣ → ℂ := fun x => χ (x : ZMod p)

private theorem sum_residues {p : ℕ} [Fact p.Prime] : rowSum (residues p) = -1 := by
  have zero : ∑ x : ZMod p, χ x = 0 := by
    let v := χ (1 : ZMod p)
    have ne : v ≠ 1 := fun e => one_ne_zero (character_injective (e.trans character_zero.symm))
    have eq : (∑ x : ZMod p, χ x) * v = ∑ x : ZMod p, χ x := by
      unfold v
      rw [Finset.sum_mul]
      simp_rw [← character_add]
      exact Equiv.sum_comp (Equiv.addRight 1) χ
    exact (mul_eq_zero.mp (show (∑ x : ZMod p, χ x) * (v - 1) = 0 by
      rw [mul_sub, mul_one, eq, sub_self])).resolve_right (sub_ne_zero.mpr ne)
  rw [← (Equiv.optionSubtypeNe (0 : ZMod p)).sum_comp, Fintype.sum_option] at zero
  change χ (0 : ZMod p) + (∑ x : {x : ZMod p // x ≠ 0}, χ x.val) = 0 at zero
  rw [character_zero, add_comm] at zero
  have total := eq_neg_of_add_eq_zero_left zero
  rw [← unitsEquivNeZero.sum_comp] at total
  exact total

theorem residues_pair {p : ℕ} [Fact p.Prime] :
    (residues p, residues p) ∈ normalizedPairs p (ZMod p)ˣ := by
  have row : IsRow p (residues p) := fun _ => character_root _
  refine ⟨⟨row, row, fun t ne => ?_⟩, sum_residues, sum_residues⟩
  have nz : 1 - (t : ZMod p) ≠ 0 :=
    sub_ne_zero.mpr (fun e => ne (Units.ext e.symm))
  let w := Units.mk0 _ nz
  have lag : autocorrelation (residues p) t = rowSum (residues p) := by
    refine Fintype.sum_equiv (Equiv.mulRight w) _ _ fun i => ?_
    change χ (i : ZMod p) * star (χ ((i : ZMod p) * (t : ZMod p))) =
      χ ((i : ZMod p) * (1 - (t : ZMod p)))
    rw [← character_neg, ← character_add, mul_sub, mul_one, sub_eq_add_neg]
  change autocorrelation (residues p) t + autocorrelation (residues p) t = -2
  rw [lag, sum_residues, ← neg_add, one_add_one_eq_two]

theorem ten_units : Fintype.card (ZMod 11)ˣ = 10 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (by norm_num : Nat.Prime 11)]

theorem residues_at_ten :
    (residues 11, residues 11) ∈ normalizedPairs 143 (ZMod 11)ˣ := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨⟨row, _, lags⟩, neg⟩ := residues_pair (p := 11)
  have h : IsRow 143 (residues 11) :=
    fun i => letter_of_dvd (by decide : 11 ∣ 143) (row i)
  exact ⟨⟨h, h, lags⟩, neg⟩

end ConductorDescent.Examples
