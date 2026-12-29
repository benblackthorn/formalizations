module

public import BHC5FirstProjection
public import BHC5ClockPower
public import BHC5TensorPair
public import BHC5SeedLetters

public section

/-! One actual signed rectangle after regrouping BOTH ordered phase axes.
The single Galois exponent u acts entrywise on the entire input matrix. -/

noncomputable section
open BHP3Rect BHP3Rect.Gauss
open scoped ComplexConjugate
namespace Butson.SheetMeasure.Physical

variable {q : ℕ} [NeZero q]

/-- Seed matrix tensored with the order-`q` Fourier matrix. -/
@[expose] def inflated (χ : Phase ℂ) (ξ : ℂ) :
    Matrix (Axis × ZMod q) (Axis × ZMod q) ℂ :=
  Matrix.of fun i j => seedInput χ i.1 j.1 * Partial.fourier ξ i.2 j.2

/-- Raise each entry of the inflated matrix to the same unit power. -/
@[expose] def raised (χ : Phase ℂ) (ξ : ℂ) (u : (ZMod q)ˣ) :
    Matrix (Axis × ZMod q) (Axis × ZMod q) ℂ :=
  Matrix.of fun i j => inflated χ ξ i j ^ (u : ZMod q).val

/-- Reorder physical entries into seed cells and Fourier cells. -/
@[expose] def cells (q : ℕ) : (Site × Partial.Sites q) ≃
    ((Axis × ZMod q) × (Axis × ZMod q)) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem phase_pow (χ : Phase ℂ) (x : F) (s : ℕ) :
    χ.val x ^ s = χ.val ((s : F) * x) := by
  induction s with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, χ.zero]
  | succ s ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, χ.add]

theorem one_unit (χ : Phase ℂ) (ξ : ℂ) (h : 5 ∣ q) (u : (ZMod q)ˣ)
    (i j : Axis × ZMod q) :
    raised χ ξ u i j =
      seedInput (SeedLetters.powered χ (↑(ZMod.unitsMap h u) : F)) i.1 j.1 *
      Partial.raw ξ u i.2 j.2 := by
  have red : (↑(ZMod.unitsMap h u) : F) = ((u : ZMod q).val : F) := by
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
  simp only [raised, inflated, Matrix.of_apply, mul_pow, seedInput, red,
    phase_pow, SeedLetters.powered, Partial.raw]

theorem raised_entry (χ : Phase ℂ) (ξ : ℂ) (h : 5 ∣ q) (u : (ZMod q)ˣ)
    (x y : Site × Partial.Sites q) :
    rectangle (raised χ ξ u) (cells q x) (cells q y) =
      literal χ (10 : ℂ)⁻¹ (↑(ZMod.unitsMap h u) : F) x.1 y.1 *
      rectangle (Partial.raw ξ u) x.2 y.2 := by
  rw [SeedLetters.physical]
  rcases x with ⟨⟨i,j⟩, a,b⟩
  rcases y with ⟨⟨k,l⟩, c,d⟩
  change rectangle (raised χ ξ u) ((i,a),(j,b)) ((k,c),(l,d)) = _
  simp only [rectangle, Matrix.of_apply, one_unit χ ξ h u, Fintype.card_prod,
    Nat.cast_mul, mul_inv, map_mul]
  ring

variable {D P : Type*} [Group D] [Group P]

theorem paired_entry (χ : Phase ℂ) (h : 5 ∣ q) {ξ : ℂ} (hz : IsPrimitiveRoot ξ q)
    (hq : (q : ℂ) ≠ 0) (B : (ZMod 5)ˣ → D) (T : P)
    (A : D →* Matrix Site Site ℂ) (W : P →* Matrix (Partial.Sites q) (Partial.Sites q) ℂ)
    (seed : ∀ v, A (B v) = literal χ (10 : ℂ)⁻¹ (v : F))
    (clock : W T = Partial.T q ξ) (u : (ZMod q)ˣ) (x y : Site × Partial.Sites q) :
    Moments.productAction A W (pair h B T u) x y =
      rectangle (raised χ ξ u) (cells q x) (cells q y) := by
  change A (B (ZMod.unitsMap h u)) x.1 y.1 *
    W (T ^ (↑(u⁻¹) : ZMod q).val) x.2 y.2 = _
  rw [seed, map_pow, clock, ← Partial.clock_power hz hq u, raised_entry χ ξ h u]

end Butson.SheetMeasure.Physical
end
