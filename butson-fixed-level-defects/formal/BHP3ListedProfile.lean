module

public import BHP3ListedFixed
public import BHP3ListedMoving
public import BHP3GaussProviderR2
import BHP3SpectralComplex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Data.Fintype.BigOperators

public section

/- The gauge and the primitive fifth roots have different
multiplicities. Separate the mate bit even on reciprocal pairs. -/
namespace BHP3Rect.Spectrum.Listed
open Polynomial BHP3CRT.Cubic

/-- Distinct labels for the static eigenvalues and the two moving families. -/
abbrev Point := Static ⊕ (Dir × Bool)

/-- Eigenvalue from the fifth root and the two chosen triples of cubic roots. -/
@[expose] noncomputable def value (z : ℂ) (r w : Fin 3 → ℂ) : Point → ℂ
  | .inl a => stable z a
  | .inr j => moving z r w j.1 j.2

/-- Multiplicity assigned to each spectral label before taking powers. -/
@[expose] def weight : Point → ℕ
  | .inl a => stableMult a
  | .inr j => movingMult j.2

theorem sum_bool (f : Bool → ℕ) : (∑ b, f b) = f false + f true := by
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide,
    Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)), Finset.sum_singleton]

theorem inventory (f : ℕ → ℕ) :
    (∑ i : Point, f (weight i)) =
      f 19 + f 1 + 4*f 2 + 12*(f 4 + f 2) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change ((∑ b : Bool, f (stableMult (.inl b))) + ∑ _i : Fin 4, f 2) +
    (∑ _d : Dir, ∑ b : Bool, f (movingMult b)) = _
  have h : Fintype.card Dir = 12 := by simp [Dir, Route]
  simp only [sum_bool, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h,
    smul_eq_mul]; rfl

theorem size_and_squares :
    Fintype.card Point = 30 ∧ (∑ i, weight i) = 100 ∧
    (∑ i, (weight i)^2) = 618 ∧ (∑ i, (weight i)^2) - 19^2 = 257 := by
  have hs : (∑ i, weight i) = 100 := (inventory (fun n => n)).trans (by decide)
  have hq : (∑ i, (weight i)^2) = 618 :=
    (inventory (fun n => n^2)).trans (by decide)
  exact ⟨by simp [Point, Static, Dir, Route], hs, hq, by rw [hq]; decide⟩

theorem production {z : ℂ} (hz : IsPrimitiveRoot z 5) {r w : Fin 3 → ℂ}
    (hr : Generic z r) (hw : Generic (z^2) w) :
    (literal (Integral.powers z hz.pow_eq_one) (10 : ℂ)⁻¹ 1).charpoly =
      ∏ i, ((X : ℂ[X]) - C (value z r w i))^weight i := by
  rw [at_root z hz, Fintype.prod_sum_type]
  change _ = (∏ i : Static, ((X : ℂ[X]) - C (stable z i))^stableMult i) *
    (∏ j : Dir × Bool, ((X : ℂ[X]) - C (moving z r w j.1 j.2))^movingMult j.2)
  rw [stable_weighted hz, moving_weighted hz.pow_eq_one hr hw, mul_assoc
    ((X-1)^19 * (X+1) * (phi (X : ℂ[X]))^2)]

end BHP3Rect.Spectrum.Listed
