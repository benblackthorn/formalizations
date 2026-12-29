module

public import BHP3LiteralGauge
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import BHC5GeneratedPeak
import BHC5ClosedDet

public section

/-! From the printed signed rectangle to every cyclic or joint seed word.
Only nonzero powers preserve the balance test. On a lifted unit the
reduction may be supplied by any unital residue map to ZMod 5. -/

noncomputable section
open BHP3Rect BHP3Rect.Gauss
namespace Butson.SheetMeasure.SeedLetters

/-- Precompose the character with multiplication by the exponent multiplier. -/
@[expose] def powered (χ : Phase ℂ) (u : F) : Phase ℂ where
  val x := χ.val (u * x)
  zero := by rw [mul_zero, χ.zero]
  add x y := by rw [mul_add, χ.add]

theorem nontrivial (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (u : F) :
    (powered (Integral.powers ζ hζ.pow_eq_one) u).val 1 ≠ 1 ↔ u ≠ 0 := by
  constructor
  · intro hn zero
    subst u
    apply hn
    change (Integral.powers ζ hζ.pow_eq_one).val (0 * 1) = 1
    rw [zero_mul, Phase.zero]
  · intro hu collapsed
    change ζ ^ (u * 1).val = 1 at collapsed
    rw [mul_one] at collapsed
    have dvd := (hζ.pow_eq_one_iff_dvd u.val).mp collapsed
    have hp : 0 < u.val := Nat.pos_of_ne_zero (fun h => hu ((ZMod.val_eq_zero u).mp h))
    exact (not_le_of_gt (ZMod.val_lt u)) (Nat.le_of_dvd hp dvd)

theorem physical (χ : Phase ℂ) (u : F) :
    literal χ (10 : ℂ)⁻¹ u = rectangle (seedInput (powered χ u)) := by
  rw [← literal_rectangle]
  apply Matrix.ext
  intro i j
  simp only [literal, Matrix.of_apply, powered, one_mul]

theorem letter (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (u : F) (hu : u ≠ 0)
    {M : Matrix Axis Axis ℂ} (hm : M ∈ Butson.LinearDephase.gauge Axis ℂ) :
    let B := literal (Integral.powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ u
    B * B.conjTranspose = 1 ∧ B.mulVec (fun p => M p.1 p.2) = (fun p => M p.1 p.2) := by
  dsimp only
  rw [physical]
  have hn := (nontrivial ζ hζ u).mpr hu
  exact ⟨rectangle_unitary (seed_flat _) (seed_rows _ hn) (seed_columns _ hn),
    rectangle_fixes_gauge (seed_flat _) (seed_rows _ hn) (seed_columns _ hn) hm⟩

variable {D σ : Type*} [Group D] [TopologicalSpace D]

theorem word (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)
    (ρ : D →* Matrix Site Site ℂ) (cρ : Continuous (fun x => ρ x))
    (gen : σ → D) (u : σ → F) (valid : ∀ t, u t ≠ 0)
    (image : ∀ t, ρ (gen t) = literal (Integral.powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ (u t))
    {M : Matrix Axis Axis ℂ} (hm : M ∈ Butson.LinearDephase.gauge Axis ℂ)
    {x : D} (hx : x ∈ closure (Subgroup.closure (Set.range gen) : Set D)) :
    ρ x * (ρ x).conjTranspose = 1 ∧
      (ρ x).mulVec (fun p => M p.1 p.2) = (fun p => M p.1 p.2) ∧
      (ρ x).det ∈ ({1, -1} : Set ℂ) := by
  have good : ∀ y ∈ Set.range gen, ρ y * (ρ y).conjTranspose = 1 ∧
      (ρ y).mulVec (fun p => M p.1 p.2) = (fun p => M p.1 p.2) := by
    rintro _ ⟨t, rfl⟩
    rw [image]
    exact letter ζ hζ (u t) (valid t) hm
  have signs : ∀ y ∈ Set.range gen, (ρ y).det ^ 2 = 1 := by
    rintro _ ⟨t, rfl⟩
    rw [image]
    exact literal_det_square _ (u t) (letter ζ hζ (u t) (valid t) hm).1
  have p := on_closed_words ρ cρ (fun i => M i.1 i.2) _ good hx
  exact ⟨p.1, p.2, signs_on_closed_words ρ cρ _ signs hx⟩

end Butson.SheetMeasure.SeedLetters
end
