module

public import BHKarlssonStatement
public import BHC5CurveRows
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Independent copies of the first chart in the outer rows. Marking the family
keeps the original tensor entries on the preferred row and column, even if the
outer Hadamard matrix was supplied without a normalization. -/

public section

noncomputable section

namespace BHRowChart

open Filter BHKarlsson BHT11Amplify
open BHPrintedPair.P8 (base atFirst)
open Butson.SheetMeasure.CurveRows (rows)
open scoped Topology

/-- Paired outer and inner labels for either axis. -/
abbrev Site (I : Type) := I × Fin 6

/-- The three seed parameters chosen separately for every outer row. -/
abbrev Parameters (I : Type) := I → Point

/-- The entrywise product space for analytic families. -/
abbrev Entries (I : Type) := Site I → Site I → ℂ

/-- The matrix of phase velocities over either ground field. -/
abbrev Array (I R : Type) := Matrix (Site I) (Site I) R

variable {I : Type}

/-- Insert the copy indexed by the outer row, independently of the outer column. -/
@[expose] def family (K : Matrix I I ℂ) (F : Point → Seed) (x : Parameters I) : Entries I :=
  fun i j => K i.1 j.1 * F (x i.1) i.2 j.2

/-- Arrays independent of the outer column, vanishing on both inner axes. -/
@[expose] def slice (I R : Type) [Field R] : Submodule R (Array I R) where
  carrier := {X | (∀ i a j k b, X (i, a) (j, b) = X (i, a) (k, b)) ∧
    (∀ i a j, X (i, a) (j, 0) = 0) ∧ ∀ i j b, X (i, 0) (j, b) = 0}
  zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := fun {_ _} h k =>
    ⟨fun i a j l b => congrArg₂ (· + ·) (h.1 i a j l b) (k.1 i a j l b),
      fun i a j => (congrArg₂ (· + ·) (h.2.1 i a j) (k.2.1 i a j)).trans (zero_add _),
      fun i j b => (congrArg₂ (· + ·) (h.2.2 i j b) (k.2.2 i j b)).trans (zero_add _)⟩
  smul_mem' := fun t _ h =>
    ⟨fun i a j k b => congrArg (t • ·) (h.1 i a j k b),
      fun i a j => (congrArg (t • ·) (h.2.1 i a j)).trans (smul_zero _),
      fun i j b => (congrArg (t • ·) (h.2.2 i j b)).trans (smul_zero _)⟩

/-- Real span of the same labelled arrays with rational coefficients. -/
@[expose] def extend (V : Submodule ℚ (Array I ℚ)) : Submodule ℝ (Array I ℝ) :=
  Submodule.span ℝ (Set.range fun X : V => Matrix.of fun i j => Rat.castHom ℝ (X.val i j))

variable [Fintype I]

/-- All rational tangent directions at the tensor, before any dephasing. -/
@[expose] def rationalRows (K : Matrix I I ℂ) : Submodule ℚ (Array I ℚ) :=
  rows (Rat.castHom ℂ) (product K base)

/-- The analytic immersion and its exact orthogonality, with local parameter recovery. -/
@[expose] def Immersion (K : Matrix I I ℂ) (F : Point → Seed) : Prop :=
  Matrix.of (family K F 0) = product K base ∧
  AnalyticAt ℝ (family K F) 0 ∧ Function.Injective (fderiv ℝ (family K F) 0) ∧
  (∃ R : Entries I → Parameters I, AnalyticAt ℝ R (family K F 0) ∧
    ∀ᶠ x in 𝓝 0, R (family K F x) = x) ∧
  ∀ᶠ x in 𝓝 0, hadamard (Matrix.of (family K F x)) ∧
    ∀ o : I, (∀ i, family K F x i (o, 0) = product K base i (o, 0)) ∧
      ∀ j, family K F x (o, 0) j = product K base (o, 0) j

/-- An injective linear angular derivative with at least two surviving dimensions
per outer row modulo the real span of the full rational tangent. -/
@[expose] def Speeds (K : Matrix I I ℂ) (F : Point → Seed) : Prop :=
  ∃ D : Parameters I →ₗ[ℝ] Array I ℝ,
    Function.Injective D ∧ Module.finrank ℝ (LinearMap.range D) = 3 * Fintype.card I ∧
    (∀ v i j, HasDerivAt (fun t : ℝ => family K F (t • v) i j)
      (Complex.I * product K base i j * ((D v) i j : ℂ)) 0) ∧
    LinearMap.range D ≤ slice I ℝ ⊓ rows Complex.ofRealHom (product K base) ∧
    2 * Fintype.card I ≤ Module.finrank ℝ
      ((LinearMap.range D).map (extend (rationalRows K)).mkQ)

/-- The slice meets the rational tangent span exactly in the scalar extension
of its own rational tangent, with one dimension per outer row. -/
@[expose] def Intersection (K : Matrix I I ℂ) : Prop :=
  slice I ℝ ⊓ extend (rationalRows K) = extend (slice I ℚ ⊓ rationalRows K) ∧
  Module.finrank ℝ ↥(slice I ℝ ⊓ extend (rationalRows K)) = Fintype.card I

/-- The rational dimension from the dephased seed calculation. -/
@[expose] def seedCount : Prop :=
  Module.finrank ℚ ↥(Submodule.span ℚ (atFirst (Rat.castHom ℂ) base 0)) = 1

/-- Transport any first chart and the rational seed dimension to every outer Hadamard. -/
@[expose] def claim : Prop :=
  ∀ (F : Point → Seed), Chart false F → seedCount →
    ∀ {J : Type} [Fintype J] [Nonempty J] (K : Matrix J J ℂ), hadamard K →
      Immersion K F ∧ Intersection K ∧ Speeds K F

end BHRowChart

end
