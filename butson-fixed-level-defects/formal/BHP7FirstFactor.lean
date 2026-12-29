module

public import BHP7SignGram
public import BHC5TowerBalance
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.Ring.Parity

public section

/-! The sign factor is first. Every unit modulo eight gives the
same first matrix, and no unit acts independently on the two inputs. -/

noncomputable section
open scoped ComplexConjugate
open Butson.SheetMeasure
namespace Butson.EightGap

variable {I J : Type} [Fintype J] [DecidableEq J]

/-- Regard the real tensor factor as a complex matrix. -/
@[expose] def liftK (K : Matrix J J ℝ) : Matrix J J ℂ := Matrix.of fun i j => (K i j : ℂ)

/-- Tensor product with the real factor in the outer coordinates. -/
@[expose] def ordered (K : Matrix J J ℝ) (H : Matrix I I ℂ) : Matrix (J × I) (J × I) ℂ :=
  Matrix.of fun x y => liftK K x.1 y.1 * H x.2 y.2

omit [Fintype J] [DecidableEq J] in
theorem fixed_sign (K : Matrix J J ℝ) (i j : J) :
    conj (liftK K i j) = liftK K i j := Complex.conj_ofReal _

private theorem gram_cast (A : J → J → ℝ)
    (g : ∀ i k, (∑ l, A i l * A k l) = if i = k then (Fintype.card J : ℝ) else 0) :
    Physical.Gram (fun i j => (A i j : ℂ)) := by
  intro i k
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, g]
  by_cases h : i = k <;> simp [h]

theorem RealHadamard.balanced {K : Matrix J J ℝ} (h : RealHadamard K) :
    Physical.Balanced (liftK K) := by
  refine ⟨?_, gram_cast (fun i l => K i l) h.rows, gram_cast (fun i l => K l i) h.columns⟩
  intro i j
  rw [fixed_sign]
  change (K i j : ℂ) * (K i j : ℂ) = 1
  rw [← Complex.ofReal_mul, h.square, Complex.ofReal_one]

theorem is_odd (u : (ZMod 8)ˣ) : Odd (u : ZMod 8).val :=
  Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (by decide : 2 ∣ (8 : ℕ)) (ZMod.val_coe_unit_coprime u))

theorem signs_unchanged {K : Matrix J J ℝ} (h : RealHadamard K)
    (u : (ZMod 8)ˣ) (i j : J) :
    (liftK K i j) ^ (u : ZMod 8).val = liftK K i j := by
  change (K i j : ℂ) ^ (u : ZMod 8).val = (K i j : ℂ)
  rcases h.sign i j with e | e
  · rw [e, Complex.ofReal_one, one_pow]
  · rw [e, Complex.ofReal_neg, Complex.ofReal_one, (is_odd u).neg_one_pow]

theorem ordered_twist {K : Matrix J J ℝ} (h : RealHadamard K) (H : Matrix I I ℂ)
    (u : (ZMod 8)ˣ) :
    Cyclo.twist (ordered K H) u = ordered K (Cyclo.twist H u) := by
  apply Matrix.ext
  intro x y
  simp only [Cyclo.twist, ordered, Matrix.of_apply, mul_pow, signs_unchanged h]

theorem ordered_upper {K : Matrix J J ℝ} (h : RealHadamard K) {H : Matrix I I ℂ}
    (hh : ∀ i j, H i j ^ 8 = 1) (x y : J × I) :
    ordered K H x y ^ 8 = 1 := by
  have sq : liftK K x.1 y.1 ^ 2 = 1 := by
    rw [pow_two]
    change (K x.1 y.1 : ℂ) * (K x.1 y.1 : ℂ) = 1
    rw [← Complex.ofReal_mul, h.square, Complex.ofReal_one]
  rw [ordered, Matrix.of_apply, mul_pow, hh, mul_one,
    show (8 : ℕ) = 2 * 4 from rfl, pow_mul, sq, one_pow]

theorem ordered_balanced [Fintype I] [DecidableEq I]
    {K : Matrix J J ℝ} (h : RealHadamard K) {H : Matrix I I ℂ}
    (hh : Physical.Balanced H) : Physical.Balanced (ordered K H) :=
  Physical.balanced_pair h.balanced hh

end Butson.EightGap
end
