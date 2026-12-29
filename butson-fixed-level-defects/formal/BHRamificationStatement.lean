module

public import BHRamificationData
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Scope of the cited reconstruction input and the separate tests at the
printed seed. The implication uses actual labelled roots, not an analytic
parameterization or a smoothness hypothesis. -/

public section

noncomputable section

namespace BHRamification

open BHPrintedPair.P8 (base)
open BHWholeGerm (Seed Point Family Solution)
open scoped ComplexConjugate

/-- A corner or a neighbouring block in the framed order. -/
abbrev Block := Matrix (Fin 3) (Fin 3) ℂ

/-- The four-phase corner. -/
@[expose] def corner (z : Quad) : Block :=
  Matrix.of ![![1,1,1],![1,z 0,z 1],![1,z 2,z 3]]

/-- The horizontal block, or transpose of the vertical block. -/
@[expose] def side (z : Quad) (x : Triple) : Block :=
  Matrix.of ![fun _ => 1,x,fun j => mate z (x j)]

/-- Formal sharp on the entries of a side block, before physicality is known. -/
@[expose] def sharp (B : Block) : Block := Matrix.of fun i j => (B i j)⁻¹

/-- The original row belonging to each framed row. -/
@[expose] def rows : Fin 6 → Fin 6 := ![0,2,1,3,4,5]

/-- The original column belonging to each framed column. -/
@[expose] def cols : Fin 6 → Fin 6 := ![2,3,5,0,1,4]

/-- Frame and dephase a labelled matrix whose first row is one. -/
@[expose] def frame (H : Seed) : Seed :=
  fun i j => H (rows i) (cols j) * conj (H (rows i) 2)

/-- The upper or left three positions, followed by the remaining three. -/
@[expose] def pos (second : Bool) : Fin 3 → Fin 6 :=
  if second then ![3,4,5] else ![0,1,2]

/-- Select one of the four blocks. -/
@[expose] def block (H : Seed) (a b : Bool) : Block :=
  Matrix.of fun i j => H (pos a i) (pos b j)

/-- Positions within a block. -/
@[expose] def localIndex : Fin 6 → Fin 3 := ![0,1,2,0,1,2]

/-- The ordered square with the forced physical completion in (S.2.15). -/
@[expose] def assemble (z : Quad) (x p : Triple) : Seed :=
  let E := corner z
  let B := side z x
  let C := (side (tr z) p).transpose
  let D := -(C * E.conjTranspose * (B⁻¹).conjTranspose)
  fun i j => (if i.val < 3 then (if j.val < 3 then E else B)
    else (if j.val < 3 then C else D)) (localIndex i) (localIndex j)

/-- Three distinct labels of the cubic, with all side guards of (S.2.27).
The resultant test is nonvanishing of the denominator on every root. -/
@[expose] def SideRegular (z : Quad) (u : ℂ) (x : Triple) : Prop :=
  delta z ≠ 0 ∧ c6 z ≠ 0 ∧ Function.Injective x ∧
  (∀ j, cubic z u (x j) = 0) ∧ (∀ j, den z (x j) ≠ 0) ∧
  (∀ i j, side z x i j ≠ 0) ∧ (side z x).det ≠ 0 ∧ (sharp (side z x)).det ≠ 0

/-- Explicit consequence used from Cárdenes Wuttig and Tindall, Definition 20,
Theorem 21 and the product, companion and matching identities (S.2.24)–(S.2.26),
(S.2.36)–(S.2.37), (S.2.42). The affine minus substitution supplies the vertical
product and the companion formulas supply the parent equations. -/
@[expose] def Reconstruction : Prop :=
  ∀ (z : Quad) (u : ℂ) (x p : Triple), (∀ i, z i * conj (z i) = 1) →
    u^2 - U z * u + V z = 0 → (corner z).det ≠ 0 →
    SideRegular z u x → SideRegular (tr z) (vertical z u) p →
    (omega z).im = 0 → (omega z).re ≤ 0 → Solution (assemble z x p)

/-- Algebraic substitutions on one side of the printed seed. -/
@[expose] def SideTests (z : Quad) (w : ℂ) (x : Triple) : Prop :=
  U z = 2 * w ∧ V z = w^2 ∧ delta z ≠ 0 ∧ c6 z ≠ 0 ∧
  (∀ j, cubic z w (x j) = 0) ∧ (∀ j, den z (x j) ≠ 0) ∧ (side z x).det ≠ 0

/-- The indicated frame at the actual printed matrix and its numerical guards. -/
@[expose] def seedTests : Prop :=
  block (frame base) false false = corner z0 ∧
  block (frame base) false true = side z0 x0 ∧
  block (frame base) true false = (side (tr z0) p0).transpose ∧
  (corner z0).det ≠ 0 ∧ SideTests z0 w0 x0 ∧ SideTests (tr z0) (-w0) p0

/-- The discriminant derivative in the fourth angle at the seed. -/
@[expose] def derivativeTest : Prop :=
  HasDerivAt (fun θ : ℝ => (omega ![z0 0,z0 1,z0 2,-Complex.exp (Complex.I * (θ : ℂ))]).re)
    (34 + 24 * Real.sqrt 2) 0

/-- The matched regular reconstruction and seed checks give analytic coordinates
with analytic recovery in the original labelling, even at the product double root. -/
@[expose] def claim : Prop :=
  Reconstruction → seedTests → derivativeTest →
    ∃ (F : Point → Seed) (R : Seed → Point), Family F R

end BHRamification
end
