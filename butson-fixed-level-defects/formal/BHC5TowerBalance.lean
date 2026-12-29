module

public import BHC5RawUnitBalance
public import BHC5TowerLevel
public import BHC5RationalRows

public section

noncomputable section
open Butson.FourierLetter BHP3Rect BHP3Rect.Gauss
open scoped ComplexConjugate
namespace Butson.SheetMeasure.Physical
open Partial

variable {q r : ℕ} [NeZero q] {ξ ζ : ℂ}

theorem twist_tensor (χ : Phase ℂ) (ξ : ℂ) (u : (ZMod q)ˣ) (r : ℕ) :
    Cyclo.twist (tower q r χ ξ) u = Moments.tensor r (raised χ ξ u) := by
  apply Matrix.ext
  intro i j
  change (∏ t, inflated χ ξ (i t) (j t)) ^ (u : ZMod q).val =
    ∏ t, inflated χ ξ (i t) (j t) ^ (u : ZMod q).val
  rw [Finset.prod_pow]

theorem twist_one (h : 5 ∣ q) (χ : Phase ℂ) (ξ : ℂ) (r : ℕ) :
    Cyclo.twist (tower q r χ ξ) (1 : (ZMod q)ˣ) = tower q r χ ξ := by
  have hq : 5 ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) h
  let : Fact (1 < q) := ⟨lt_of_lt_of_le (by decide : 1 < 5) hq⟩
  apply Matrix.ext
  intro i j
  change tower q r χ ξ i j ^ (1 : ZMod q).val = _
  rw [ZMod.val_one, pow_one]

theorem twist_balanced (hζ : IsPrimitiveRoot ζ 5) (hz : IsPrimitiveRoot ξ q)
    (h : 5 ∣ q) (u : (ZMod q)ˣ) (r : ℕ) :
    Balanced (Cyclo.twist (tower q r (Integral.powers ζ hζ.pow_eq_one) ξ) u) := by
  let χ := Integral.powers ζ hζ.pow_eq_one
  let ψ := SeedLetters.powered χ (↑(ZMod.unitsMap h u) : F)
  have : Nontrivial (ZMod 5) := ⟨0, 1, by decide⟩
  have ne : ψ.val 1 ≠ 1 :=
    (SeedLetters.nontrivial ζ hζ _).mpr (ZMod.unitsMap h u).ne_zero
  have base : Balanced (seedInput ψ) := ⟨seed_flat _, seed_rows _ ne, seed_columns _ ne⟩
  rw [twist_tensor]
  apply balanced_tensor
  have eq : raised χ ξ u = Matrix.of (fun i j : Axis × ZMod q =>
      seedInput ψ i.1 j.1 * raw ξ u i.2 j.2) := Matrix.ext (one_unit χ ξ h u)
  rw [eq]
  exact balanced_pair base (raw_balanced hz u)

theorem tower_balanced (hζ : IsPrimitiveRoot ζ 5) (hz : IsPrimitiveRoot ξ q)
    (h : 5 ∣ q) (r : ℕ) :
    Balanced (tower q r (Integral.powers ζ hζ.pow_eq_one) ξ) := by
  have a := twist_balanced hζ hz h 1 r
  rw [twist_one h] at a
  exact a

end Butson.SheetMeasure.Physical
end
