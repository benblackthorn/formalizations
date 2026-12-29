module

public import BHC5PrimitiveRectangle
public import BHC5PairedEntry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

public section

/-! Literal level on the same ordered letters as the signed-operator
calculation. Every seed label is held fixed; just one Fourier slot in
the positive tensor is varied. -/

noncomputable section
open BHP3Rect BHP3Rect.Gauss
open Butson.FourierLetter
namespace Butson.SheetMeasure.Physical
open BHP3Rect.Transport renaming cell → seedDigit

/-- Row or column words carrying a seed index and a Fourier residue at each position. -/
abbrev Word (q r : ℕ) := Fin r → Axis × ZMod q

/-- Ordinary tensor power of the seed after Fourier inflation. -/
@[expose] def tower (q r : ℕ) [NeZero q] (χ : Phase ℂ) (ξ : ℂ) : Matrix (Word q r) (Word q r) ℂ :=
  Moments.tensor r (inflated (q := q) χ ξ)

variable {q r : ℕ} [NeZero q] {ξ ζ : ℂ}

/-- Word with the same seed index in every position and the given Fourier coordinates. -/
def locked (i : Axis) (a : Fin r → ZMod q) : Word q r := fun t => (i, a t)

/-- Fourier word equal to one at a chosen position and zero elsewhere. -/
def pulse (q : ℕ) (k : Fin r) : Fin r → ZMod q := fun t => if t = k then 1 else 0

theorem separated (χ : Phase ℂ) (i j : Axis) (a b : Fin r → ZMod q) :
    tower q r χ ξ (locked i a) (locked j b) =
      seedInput χ i j ^ r * ∏ t : Fin r, Partial.fourier ξ (a t) (b t) := by
  change (∏ t : Fin r, seedInput χ i j * Partial.fourier ξ (a t) (b t)) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem pulse_product (h : 5 ∣ q) (k : Fin r) :
    (∏ t : Fin r, Partial.fourier ξ (pulse q k t) (pulse q k t)) = ξ := by
  have hq : 5 ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) h
  let : Fact (1 < q) := ⟨lt_of_lt_of_le (by decide : 1 < 5) hq⟩
  rw [Finset.prod_eq_single k]
  · simp only [pulse, ite_true, Partial.fourier, one_mul, tone, ZMod.val_one, pow_one]
  · intro t _ ne
    simp only [pulse, ite_eq_right ne, Partial.fourier, zero_mul, tone, ZMod.val_zero, pow_zero]
  · intro bad
    exact (bad (Finset.mem_univ k)).elim

theorem primitive_cross (χ : Phase ℂ) (h : 5 ∣ q) (k : Fin r) (i j : Axis) :
    let H := tower q r χ ξ
    let a := locked i (0 : Fin r → ZMod q)
    let b := locked j (0 : Fin r → ZMod q)
    let u := locked i (pulse q k)
    let v := locked j (pulse q k)
    H u v * H a b = ξ * (H u b * H a v) := by
  dsimp only
  rw [separated, separated, separated, separated, pulse_product h k]
  simp only [Pi.zero_apply, Partial.fourier, zero_mul, mul_zero, tone,
    ZMod.val_zero, pow_zero, Finset.prod_const, one_pow]
  ring

omit [NeZero q] in
theorem exponent (z : ℂ) (e : z ^ q = 1) (n : ℕ) : (z ^ n) ^ q = 1 := by
  rw [← pow_mul, Nat.mul_comm n q, pow_mul, e, one_pow]

omit [NeZero q] in
theorem inflated_upper (hζ : IsPrimitiveRoot ζ 5) (hz : IsPrimitiveRoot ξ q)
    (h : 5 ∣ q) (i j : Axis × ZMod q) :
    inflated (q := q) (Integral.powers ζ hζ.pow_eq_one) ξ i j ^ q = 1 := by
  have e := (hζ.pow_eq_one_iff_dvd q).mpr h
  change (ζ ^ (seedDigit i.1 j.1).val * ξ ^ (i.2 * j.2).val) ^ q = 1
  rw [mul_pow, exponent ζ e, exponent ξ hz.pow_eq_one, one_mul]

theorem tower_upper (hζ : IsPrimitiveRoot ζ 5) (hz : IsPrimitiveRoot ξ q)
    (h : 5 ∣ q) (x y : Word q r) :
    tower q r (Integral.powers ζ hζ.pow_eq_one) ξ x y ^ q = 1 := by
  change (∏ t : Fin r, inflated (q := q) (Integral.powers ζ hζ.pow_eq_one) ξ
    (x t) (y t)) ^ q = 1
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one (fun t _ => inflated_upper hζ hz h (x t) (y t))

theorem tower_least (hζ : IsPrimitiveRoot ζ 5) (hz : IsPrimitiveRoot ξ q)
    (h : 5 ∣ q) (hr : 0 < r) :
    IsLeast (Level.attainable (tower q r (Integral.powers ζ hζ.pow_eq_one) ξ)) q := by
  let k : Fin r := ⟨0, hr⟩
  let i : Axis := (false, 0)
  exact least_from_cross hz (locked i (0 : Fin r → ZMod q)) (locked i (pulse q k))
    (locked i (0 : Fin r → ZMod q)) (locked i (pulse q k))
    (primitive_cross _ h k i i) (tower_upper hζ hz h)

end Butson.SheetMeasure.Physical
end
