module

public import BHP8ArrayGeometry
public import BHT11AmplifyStatement
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! The local solution set at the labelled order-six matrix. Coordinates
are ordinary entries, with no identification under permutations or phases. -/

public section

namespace BHWholeGerm

open Filter BHT11Amplify
open BHPrintedPair.P8 (base atFirst)
open scoped Topology

/-- Four real parameters centred at zero. -/
abbrev Point := Fin 4 → ℝ

export BHPrintedPair.P8 (Seed)

/-- A Hadamard matrix with its original first row and column equal to one. -/
@[expose] def Solution (H : Seed) : Prop :=
  hadamard (Matrix.of H) ∧ (∀ i, H i 0 = 1) ∧ ∀ j, H 0 j = 1

/-- The independently calculated dimension of the dephased phase tangent. -/
@[expose] def tangentCount : Prop :=
  Module.finrank ℝ ↥(Submodule.span ℝ (atFirst Complex.ofRealHom base 0)) = 4

/-- A four-parameter analytic family through the seed and a local analytic left inverse. -/
@[expose] def Family (F : Point → Seed) (R : Seed → Point) : Prop :=
  F 0 = base ∧ AnalyticAt ℝ F 0 ∧ AnalyticAt ℝ R base ∧
    (∀ᶠ x in 𝓝 0, Solution (F x)) ∧ ∀ᶠ x in 𝓝 0, R (F x) = x

/-- The family gives analytic coordinates on the entire labelled dephased
solution set in an open ambient neighbourhood. -/
@[expose] def Whole (F : Point → Seed) (R : Seed → Point) : Prop :=
  F 0 = base ∧ R base = 0 ∧
  ∃ (U : Set Point) (V : Set Seed), IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ base ∈ V ∧
    AnalyticOnNhd ℝ F U ∧ AnalyticOnNhd ℝ R V ∧
    (∀ x ∈ U, Function.Injective (fderiv ℝ F x)) ∧
    F '' U = V ∩ {H | Solution H} ∧
    (∀ x ∈ U, R (F x) = x) ∧
    ∀ H ∈ V, Solution H → R H ∈ U ∧ F (R H) = H

/-- The four-dimensional tangent count upgrades any such family to a chart of the germ. -/
@[expose] def claim : Prop :=
  tangentCount → ∀ (F : Point → Seed) (R : Seed → Point), Family F R → Whole F R

end BHWholeGerm
