module

public import ConductorDescent.Interval.Peak.Product
public import ConductorDescent.Interval.Peak.Mass
import Mathlib.Tactic.FieldSimp

/-!
# The two dimensions at a single frequency
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [CommGroup G] [Fintype G]

namespace Full

open Matrix
open scoped Matrix ComplexOrder

namespace Harmonic

variable {k : Bool → Bool → G → ℝ}

/-- A complex character of the time group in additive notation. -/
abbrev Char (G : Type u) [CommGroup G] := AddChar (Additive G) ℂ

/-- Fourier coefficient of the kernel block (i,j) at character χ. -/
@[expose]
noncomputable def view (k : Bool → Bool → G → ℝ) (i j : Bool) (χ : Char G) :=
  Dual.coeff (fun t => k i j (Additive.toMul t)) χ

private def basis (χ : Char G) : Matrix (Bool × G) Bool ℂ :=
  of fun x j => if x.1 = j then χ (Additive.ofMul x.2) else 0

private theorem entry (χ : Char G) (i j : Bool) (x : G) :
    star (χ (Additive.ofMul x)) * (block k * basis χ) (i,x) j =
      Dual.read (fun t => k i j (Additive.toMul t)) χ := by
  have s : (block k * basis χ) (i,x) j =
      ∑ y, (k i j (x⁻¹*y):ℂ) * χ (Additive.ofMul y) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    cases j <;> simp [block,basis]
  rw [s,mul_sum,Dual.read,← Equiv.sum_comp ((Equiv.mulLeft x⁻¹).trans Additive.ofMul)]
  apply sum_congr rfl
  intro y _
  change _ = χ (-Additive.ofMul x + Additive.ofMul y) * k i j (x⁻¹*y)
  rw [AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,Complex.star_def]
  ring

theorem psd (h : Setup k) (χ : Char G) :
    (of (fun i j => view k i j χ)).PosSemidef := by
  let V := basis χ
  have e (i j) : (Vᴴ * block k * V) i j =
      (Fintype.card G:ℂ) * Dual.read (fun t => k i j (Additive.toMul t)) χ := by
    rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool]
    have b (a : Bool) (x : G) :
        (Vᴴ) (i) (a,x) = if a = i then star (χ (Additive.ofMul x)) else 0 := by
      by_cases e : a = i <;> simp [V,basis,e]
    simp only [b,ite_mul,zero_mul,V,entry]
    cases i <;> simp
  have n : (Fintype.card G:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ge := (h.psd.conjTranspose_mul_mul_same V).smul
    (sq_nonneg (Fintype.card G:ℝ)⁻¹)
  convert ge using 1
  ext i j : 1
  simp only [of_apply,view,Dual.coeff,Matrix.smul_apply,Complex.real_smul,
    Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast,e,Fintype.card_additive]
  field_simp

end Harmonic

end Full

end ConductorDescent.Interval.Peak
