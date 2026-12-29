module

public import BHP6DitaReconstruction

import BHP6DitaReal

public section

noncomputable section

namespace BHP6.Dita.Rational
open Complex Site
open BHT11Prime.MarkCut
open BHMain.Exceptional
open Skew (Coord)

/-- Rational phase velocities on the six rows and columns. -/
abbrev QVel := Matrix Site Site ℚ
/-- Rational linearized row solutions with the origin axes fixed. -/
abbrev RationalTangent (c : ℂ) := marked (space (Rat.castHom ℂ) (board c)) o o

/-- Include a rational velocity array in the corresponding real space. -/
@[expose] def lift (Y : QVel) : Vel := Matrix.of fun i j => (Y i j : ℝ)

/-- Symmetric component with its diagonal removed using rational half-sums. -/
def evenQ (Y : QVel) : QVel :=
  Matrix.of fun i j => (Y i j + Y j i - Y i i - Y j j)/2

/-- Half the rational array minus half its transpose. -/
def oddQ (Y : QVel) : QVel := Matrix.of fun i j => (Y i j - Y j i)/2

/-- Ten coordinates of the skew component of a rational velocity. -/
def axes (Y : QVel) : Coord → ℚ := decode (oddQ Y)
/-- The four distinguished skew coordinates of a rational array. -/
def readQ (Y : QVel) : Fin 4 → ℚ := Skew.choose (axes Y)

theorem lift_injective : Function.Injective lift := by
  intro Y Z e
  apply Matrix.ext
  intro i j
  have f : (Y i j : ℝ) = (Z i j : ℝ) := congrArg (fun X : Vel => X i j) e
  exact_mod_cast f

theorem lift_iff (c : ℂ) (Y : QVel) : lift Y ∈ Tangent c ↔ Y ∈ RationalTangent c := by
  have pass (a : ℚ) : ofRealHom (a : ℝ) = Rat.castHom ℂ a := by
    change ((a : ℝ) : ℂ) = (a : ℂ)
    norm_cast
  unfold Tangent RationalTangent
  rw [mem_marked, mem_marked]
  change (Ordered ofRealHom (board c) (lift Y) ∧ _ ∧ _) ↔
      (Ordered (Rat.castHom ℂ) (board c) Y ∧ _ ∧ _)
  simp only [Ordered, lift, Matrix.of_apply, pass]; simp

theorem lift_even (Y : QVel) : evenPart (lift Y) = lift (evenQ Y) := by
  apply Matrix.ext
  intro i j
  simp [lift, evenPart, evenQ]

theorem lift_odd (Y : QVel) : oddPart (lift Y) = lift (oddQ Y) := by
  apply Matrix.ext
  intro i j
  simp [lift, oddPart, oddQ]

theorem lift_axis (Y : QVel) (j : Coord) :
    decode (oddPart (lift Y)) j = (axes Y j : ℝ) := by
  rw [lift_odd]
  cases j <;> simp [axes, decode, lift]

theorem lift_read (Y : QVel) :
    extract (lift Y) = fun j => (readQ Y j : ℝ) := by
  funext j
  fin_cases j <;> simp [extract, readQ, Skew.choose, lift_axis]

/-- Linear map extracting the four parameters from the rational tangent. -/
@[expose] def select (c : ℂ) : ↥(RationalTangent c) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun Y := readQ Y.val
  map_add' := by
    intro Y Z
    change readQ (Y.val + Z.val) = readQ Y.val + readQ Z.val
    funext j
    fin_cases j <;> simp [readQ, Skew.choose, axes, decode, oddQ] <;> ring
  map_smul' := by
    intro t Y
    change readQ (t • Y.val) = t • readQ Y.val
    funext j
    fin_cases j <;> simp [readQ, Skew.choose, axes, decode, oddQ] <;> ring

theorem faithful {c : ℂ} (hc : ‖c‖ = 1) : Function.Injective (select c) := by
  intro Y Z e
  change readQ Y.val = readQ Z.val at e
  apply Subtype.ext
  apply lift_injective
  have r : extract (lift Y.val) = extract (lift Z.val) := by rw [lift_read, lift_read, e]
  exact (put_extract (norm_unit hc) ((lift_iff c _).mpr Y.property)).symm.trans
    ((congrArg (put c) r).trans (put_extract (norm_unit hc) ((lift_iff c _).mpr Z.property)))

end BHP6.Dita.Rational
