module

public import BHP8ArrayGeometry
public import BHP8PeakGauge
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Span.Defs

public section

/- The unscaled eighth-root array, its ordinary word powers, and
   exactly one outer Fourier matrix at each fixed positive 8-multiple. -/
noncomputable section
namespace BHP8Eighth
open Filter
open scoped Real Topology ComplexConjugate

export BHPrintedPair.P8 (positive N rows digitRow Word WithClock base power attached)

variable {I K : Type} [Fintype I] [Field K]

/-- Linearized phase solutions with row and column `o` held fixed. -/
@[expose] def atFirst (σ : K →+* ℂ) (H : Matrix I I ℂ) (o : I) : Set (Matrix I I K) :=
  BHPrintedPair.P8.atFirst σ H o

/-- Full tangent dimension over the coefficient field embedded by `σ`. -/
@[expose] def fullRank (σ : K →+* ℂ) (H : Matrix I I ℂ) : ℕ :=
  BHPrintedPair.P8.fullRank σ H

/-- Dimension of the dephased solutions at the chosen anchor. -/
@[expose] def firstRank (σ : K →+* ℂ) (H : Matrix I I ℂ) (o : I) : ℕ :=
  Module.finrank K ↥(Submodule.span K (atFirst σ H o))

/-- Leading terms of both full defects and both rational shares for ordinary eighth-root powers. -/
@[expose] def ordinary : Prop :=
  let E := fun r => fullRank Complex.ofRealHom (power r)
  let J := fun r => fullRank (Rat.castHom ℂ) (power r)
  Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((E r : ℝ) / (N r)^2))
      atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))) ∧
    Tendsto (fun r : ℕ => (r : ℝ)^3 * ((J r : ℝ) / (N r)^2))
      atTop (𝓝 (27 / (4 * π))) ∧
    BHP8.Peak.Share E J ∧
    BHP8.Peak.Share (fun r => firstRank Complex.ofRealHom (power r) (fun _ => 0))
      (fun r => firstRank (Rat.castHom ℂ) (power r) (fun _ => 0))

/-- Leading term of the full rational share with one Fourier factor of order `q`. -/
@[expose] def withClock (q : ℕ) [NeZero q] : Prop :=
  BHP8.Peak.Share (fun r => fullRank Complex.ofRealHom (attached q r))
    (fun r => fullRank (Rat.castHom ℂ) (attached q r))

/-- Ordinary asymptotics and the full share for every fixed Fourier order divisible by eight. -/
@[expose] def eighthRootTower : Prop := ordinary ∧ ∀ (q : ℕ) [NeZero q], 8 ∣ q → withClock q

end BHP8Eighth
