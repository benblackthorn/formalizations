module

public import BHP3SeedBalance
public import BHP3GaussProviderR2
public import BHGaugeRectangle
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/-! Literal normalized B₁ on the original ordered cells. Row and column
gauge identities are separate, with the same character and no spectral
premise. The completed-square arguments are in BHP3SeedBalance. -/

noncomputable section
open BHP3Rect BHP3Rect.Gauss
open scoped ComplexConjugate
namespace Butson.SheetMeasure
open BHP3Rect.Transport renaming cell → seedDigit

/-- The order-ten seed evaluated using the specified additive character. -/
@[expose] def seedInput (χ : Phase ℂ) : Matrix Axis Axis ℂ :=
  Matrix.of fun i j => χ.val (seedDigit i j)

private theorem norm_phase (χ : Phase ℂ) (x : F) :
    χ.val x * conj (χ.val x) = 1 := by
  have five : (5 : F) = 0 := by
    simpa only [Nat.cast_ofNat] using ZMod.natCast_self 5
  have root : χ.val x ^ 5 = 1 := by
    have z : (x + x) + (x + x) + x = 0 := by
      calc
        _ = 5 * x := by ring
        _ = 0 := by rw [five, zero_mul]
    calc
      _ = χ.val ((x + x) + (x + x) + x) := by simp only [χ.add]; ring
      _ = 1 := by rw [z, χ.zero]
  let r := ‖χ.val x‖
  have pos : 0 ≤ r := norm_nonneg _
  have big : 0 < r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by positivity
  have eq : (r - 1) * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) = 0 := by
    calc
      _ = r ^ 5 - 1 := by ring
      _ = 0 := by unfold r; rw [← Complex.norm_pow, root, norm_one, sub_self]
  have one : ‖χ.val x‖ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (ne_of_gt big))
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, one, one_pow, Complex.ofReal_one]

theorem phase_conj (χ : Phase ℂ) (x : F) : conj (χ.val x) = χ.val (-x) := by
  have nz : χ.val x ≠ 0 := by
    intro he
    have k := norm_phase χ x
    rw [he, zero_mul] at k
    exact zero_ne_one k
  apply mul_left_cancel₀ nz
  rw [norm_phase, ← χ.add, add_neg_cancel, χ.zero]

theorem seed_flat (χ : Phase ℂ) (i j : Axis) :
    seedInput χ i j * conj (seedInput χ i j) = 1 :=
  norm_phase χ (seedDigit i j)

theorem seed_rows (χ : Phase ℂ) (hn : χ.val 1 ≠ 1) (i k : Axis) :
    (∑ l, seedInput χ i l * conj (seedInput χ k l)) =
      if i = k then (Fintype.card Axis : ℂ) else 0 := by
  by_cases h : i = k
  · subst k
    rw [ite_eq_left rfl]
    simp only [seed_flat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right h]
    simpa only [seedInput, Matrix.of_apply, phase_conj, ← χ.add, sub_eq_add_neg] using
      SeedBalance.off χ hn i k h

theorem seed_columns (χ : Phase ℂ) (hn : χ.val 1 ≠ 1) (j l : Axis) :
    (∑ k, seedInput χ k j * conj (seedInput χ k l)) =
      if j = l then (Fintype.card Axis : ℂ) else 0 := by
  by_cases h : j = l
  · subst l
    rw [ite_eq_left rfl]
    simp only [seed_flat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right h]
    simpa only [seedInput, Matrix.of_apply, phase_conj, ← χ.add, sub_eq_add_neg] using
      SeedBalance.off_columns χ hn j l h

theorem literal_rectangle (χ : Phase ℂ) :
    literal χ (10 : ℂ)⁻¹ 1 = rectangle (seedInput χ) := by
  have size : (Fintype.card Axis : ℂ) = 10 := by
    change (Fintype.card (Bool × ZMod 5) : ℂ) = 10
    norm_num [Fintype.card_prod, Fintype.card_bool, ZMod.card]
  apply Matrix.ext
  intro p q
  simp only [literal, Matrix.of_apply, one_mul, rectangle, size, seedInput, seedDigit,
    rect, phase_conj, sub_eq_add_neg, χ.add]

private theorem powers_ne (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    (Integral.powers ζ hζ.pow_eq_one).val 1 ≠ 1 := by
  rw [Integral.powers_one]
  exact hζ.ne_one (by norm_num)

theorem literal_fixes_rows (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (g : Axis → ℂ) :
    (literal (Integral.powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 1).mulVec (fun p => g p.1) =
      (fun p => g p.1) := by
  rw [literal_rectangle]
  exact rectangle_fixes_rows (seed_flat _) (seed_rows _ (powers_ne ζ hζ)) g

theorem literal_fixes_columns (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (g : Axis → ℂ) :
    (literal (Integral.powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 1).mulVec (fun p => g p.2) =
      (fun p => g p.2) := by
  rw [literal_rectangle]
  exact rectangle_fixes_columns (seed_flat _) (seed_columns _ (powers_ne ζ hζ)) g

end Butson.SheetMeasure
end
