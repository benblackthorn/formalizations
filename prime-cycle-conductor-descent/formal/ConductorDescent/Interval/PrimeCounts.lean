module

public import ConductorDescent.Statements.Cycles
public import Mathlib.Data.Nat.Prime.Defs
import ConductorDescent.Interval.Alphabet
import ConductorDescent.Interval.Parameters
import ConductorDescent.Boundary.Roots

/-!
# Counting letters in a sum over a prime alphabet

Average the power sums over the prime residue classes. Every nonzero
power preserves an integral sum. A geometric sum then singles out the
occurrences of one, or of any chosen letter in a vanishing list.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {p h : ℕ} {I : Type u} [Fintype I] {W : I → ℂ}

/-- The sum of the powers of one letter vanishes unless that letter is one. -/
theorem letter_sum {z : ℂ} (hz : z ∈ roots p) :
    ∑ j ∈ Finset.range p, z ^ j = (if z = 1 then (p : ℂ) else 0) := by
  by_cases eq : z = 1
  · simp [eq]
  · have zero := geom_sum_mul z p
    rw [hz, sub_self] at zero
    rw [ite_eq_right eq]
    exact (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr eq)

/-- Orthogonality for the distinguished letter one. -/
theorem occurrence_moments (pp : p.Prime) (hw : IsRow p W) :
    ((occurrences W 1 * p : ℕ) : ℂ) =
      (∑ i ∈ Finset.range (p - 1), ∑ x, W x ^ (i + 1)) + Fintype.card I := by
  have total := Finset.sum_range_succ' (fun j : ℕ => ∑ x, W x ^ j) (p - 1)
  rw [Nat.sub_add_cancel pp.one_lt.le, Finset.sum_comm] at total
  have point (x : I) :
      (∑ j ∈ Finset.range p, W x ^ j) = (if W x = 1 then (1 : ℂ) else 0) * p := by
    rw [letter_sum (hw x)]
    split <;> simp
  simp only [point, ← Finset.sum_mul, Finset.sum_boole] at total
  simpa [occurrences] using total

/-- The integral moment formula, used at sums zero and one. -/
theorem integral_count (pp : p.Prime) (hw : IsRow p W) {s : ℕ} (hs : rowSum W = s) :
    occurrences W 1 * p = (p - 1) * s + Fintype.card I := by
  have powers (i : ℕ) (lt : i < p - 1) : (∑ x, W x ^ (i + 1)) = (s : ℂ) := by
    have cop : (i + 1).Coprime p := (pp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega))).symm
    simpa only [Int.cast_natCast] using sum_pow pp.pos cop hw (s := (s : ℤ))
      (by simpa only [Int.cast_natCast] using hs)
  apply Nat.cast_injective (R := ℂ)
  rw [occurrence_moments pp hw,
    Finset.sum_congr rfl (fun i hi => powers i (Finset.mem_range.mp hi))]
  simp

/-- In a vanishing prime-alphabet list each letter accounts for the same
fraction of the sites. -/
theorem prime_count (pp : p.Prime) (hw : IsRow p W) (hs : rowSum W = 0)
    {z : ℂ} (hz : z ∈ roots p) : occurrences W z * p = Fintype.card I := by
  let V := fun i => W i / z
  have hv : IsRow p V := fun i => root_div (hw i) hz
  have sum : rowSum V = ((0 : ℕ) : ℂ) := by
    simp only [rowSum, V, div_eq_mul_inv, ← Finset.sum_mul]
    show rowSum W * z⁻¹ = _
    rw [hs, zero_mul, Nat.cast_zero]
  have occ : occurrences V 1 = occurrences W z := by
    simp only [occurrences, V, div_eq_one_iff_eq (letter_ne_zero pp.ne_zero hz)]
  simpa only [occ, mul_zero, zero_add] using integral_count pp hv sum

/-- An inventory with h occurrences of each letter gives an actual partition
of occurrences, even if several cycles have the same phase. -/
theorem uniform_cycles (hw : IsRow p W) (counts : ∀ z ∈ roots p, occurrences W z = h) :
    SplitsIntoCycles h p W := by
  let f : I → ↥(roots p) := fun i => ⟨W i, hw i⟩
  have size (z : ↥(roots p)) : Fintype.card (Fin h) = Fintype.card {i // f i = z} := by
    rw [Fintype.card_fin, Fintype.card_subtype]
    simpa only [f, Subtype.ext_iff, occurrences] using (counts z z.2).symm
  let e (z : ↥(roots p)) := Fintype.equivOfCardEq (size z)
  let a := (Equiv.prodComm (Fin h) ↥(roots p)).trans (Equiv.sigmaEquivProd _ _).symm
  let b := (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f)
  refine ⟨fun _ => 1, fun _ => norm_one, a.trans b, ?_⟩
  intro i z
  rw [one_mul]
  exact congrArg Subtype.val (e z i).2

/-- Every zero sum of length hp over the prime alphabet consists of h cycles. -/
theorem prime_cycles (pp : p.Prime) (hw : IsRow p W) (hs : rowSum W = 0)
    (size : Fintype.card I = h * p) : SplitsIntoCycles h p W := by
  refine uniform_cycles hw fun z hz => ?_
  exact Nat.eq_of_mul_eq_mul_right pp.pos ((prime_count pp hw hs hz).trans size)

end ConductorDescent.Interval
