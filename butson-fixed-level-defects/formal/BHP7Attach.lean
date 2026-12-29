module

public import BHP7SeedLevel
public import BHP7Link
public import BHP7Split
public import Mathlib.LinearAlgebra.Dimension.Finrank

import BHC5RealRows

public section

/-! Real descent uses both row orders, rational descent the common
complex solution of every unit twist modulo eight. The slice transform on
the first factor is one and the same linear equivalence throughout. -/

noncomputable section
open BHP3Rect Butson.SheetMeasure
namespace Butson.EightGap

variable {I J : Type} [Fintype I] [Fintype J]

/-- Singleton family consisting of the original Berezin matrix. -/
@[expose] def single (H : Matrix I I ℂ) := Function.const Unit (rectangle H)
/-- Berezin operators for all Galois twists of `H`. -/
@[expose] def family (H : Matrix I I ℂ) (u : (ZMod 8)ˣ) := rectangle (Cyclo.twist H u)

variable [DecidableEq I] [Nonempty I] [DecidableEq J] [Nonempty J]
    {K : Matrix J J ℝ} {H : Matrix I I ℂ}

/-- Restrict the outer coordinate change to solutions of the opposite-block equations. -/
private def restrict (k : RealHadamard K)
    {U : Type} (B : U → Matrix (I × I) (I × I) ℂ)
    (T : Submodule ℂ (Matrix (J × I) (J × I) ℂ))
    (h : ∀ Y, Y ∈ T ↔ spread K Y ∈ joint B J) : T ≃ₗ[ℂ] joint B J := by
  let e := reframe k I
  have hx : ∀ Y, Y ∈ T ↔ e Y ∈ joint B J := h
  exact
    { toFun := fun x => ⟨e x, (hx x).mp x.property⟩
      invFun := fun y => ⟨e.symm y, (hx (e.symm y)).mpr
        (by rw [e.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y)
      map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul e c x.val) }

theorem attach_real (k : RealHadamard K) (s : Core H) :
    Module.finrank ℝ (Numbered.rows Complex.ofRealHom (ordered K H)) =
      Module.finrank ℂ (joint (single H) J) := by
  rw [Cyclo.real_dimension]
  refine LinearEquiv.finrank_eq (restrict k (single H)
    (Numbered.rows (RingHom.id ℂ) (ordered K H)) ?_)
  intro Y
  rw [coupled_fixed K s.balanced]
  constructor
  · intro h a b _
    exact h a b
  · intro h a b
    exact h a b ()

theorem attach_rat (k : RealHadamard K) (s : Core H) :
    Module.finrank ℚ (Numbered.rows (Rat.castHom ℂ) (ordered K H)) =
      Module.finrank ℂ (joint (family H) J) := by
  obtain ⟨z,hz,_⟩ := s.cross
  rw [Cyclo.rational_dimension hz _ (ordered_upper k s.eighth)]
  refine LinearEquiv.finrank_eq (restrict k (family H) (Cyclo.stack 8 (ordered K H)) ?_)
  intro Y
  change (∀ u : (ZMod 8)ˣ,
    Y ∈ Numbered.rows (RingHom.id ℂ) (Cyclo.twist (ordered K H) u)) ↔ _
  constructor
  · intro h a b u
    have hu := h u
    rw [ordered_twist k, coupled_fixed K (s.powered u)] at hu
    exact hu a b
  · intro h u
    rw [ordered_twist k, coupled_fixed K (s.powered u)]
    exact fun a b => h a b u

end Butson.EightGap
end
