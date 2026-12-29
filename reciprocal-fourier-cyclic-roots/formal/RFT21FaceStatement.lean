module

public import RFT31EdgeStatement
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Setoid.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed

open Module BoundaryFibre

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
  [DecidableEq (AddChar G ℂ)]

/-- Ideal off-peak condition, with a positive shift. -/
abbrev idealOffPeak (x : G → ℂ) : Prop :=
  ∀ h : G, h ≠ 0 → ∑ g, x (g + h) / x g = -1

/-- Dephasing by the original time label 0: no shift, conjugation,
frequency permutation or other identification is imposed. -/
noncomputable abbrev phaseRelation :=
  Setoid.ker (fun x : {v : G → ℂ // (∀ g, ‖v g‖ = 1) ∧ idealOffPeak G v} =>
    fun g => x.val g / x.val 0)

/-- Equality of off-peak solutions after division by their value at zero. -/
noncomputable abbrev scalarRelation :=
  Setoid.ker (fun x : {v : G → ℂ // (∀ g, v g ≠ 0) ∧ idealOffPeak G v} =>
    fun g => x.val g / x.val 0)

/-- Signed projective beta by inclusion-exclusion on the labelled
coordinate and Fourier hyperplanes. -/
noncomputable abbrev signedBeta : ℤ :=
  let n := Fintype.card G
  let T : G → Dual ℂ (G → ℂ) := fun g => LinearMap.proj g
  let F : AddChar G ℂ → Dual ℂ (G → ℂ) := fun χ => ∑ g, χ g • T g
  let L := Sum.elim T F
  (-1 : ℤ) ^ (n - 1) *
    ∑ J : Finset (G ⊕ AddChar G ℂ), (-1 : ℤ) ^ J.card *
      ((n : ℤ) - finrank ℂ (Submodule.span ℂ (L '' (↑J : Set (G ⊕ AddChar G ℂ)))))

/-- Target power one at the trivial character and group order plus one elsewhere. -/
noncomputable abbrev idealPowers (χ : AddChar G ℂ) : ℂ :=
  if χ = 0 then 1 else (Fintype.card G : ℂ) + 1

/-- Target powers for constant off-peak value minus r. -/
noncomputable abbrev negativePowers (r : ℝ) (χ : AddChar G ℂ) : ℂ :=
  let n : ℂ := Fintype.card G
  if χ = 0 then n - (n - 1) * (r : ℂ) else n + (r : ℂ)

/-- The rectangular quotient retains both time lists and all
character equations. It does not take the radical. -/
abbrev idealScheme :=
  scheme (fun (χ : AddChar G ℂ) g => χ g) (fun χ g => χ (-g)) (idealPowers G) 0

/-- Theorem 2.1, with the zero-principal endpoint included. -/
abbrev claim : Prop :=
  _root_.Finite (Quotient (phaseRelation G)) ∧
  _root_.Finite (Quotient (scalarRelation G)) ∧
  (1 < Fintype.card G →
    Module.Finite ℂ (idealScheme G) ∧
    (finrank ℂ (idealScheme G) : ℤ) = signedBeta G ∧
    signedBeta G ≤ (Nat.choose (2 * Fintype.card G - 2) (Fintype.card G - 1) : ℤ)) ∧
  (IsAddCyclic G → (Fintype.card G).Prime →
    signedBeta G = (Nat.choose (2 * Fintype.card G - 2) (Fintype.card G - 1) : ℤ)) ∧
  ∀ r : ℝ, (0 < r ∧ ((Fintype.card G : ℝ) - 1) * r ≤ Fintype.card G) →
    finiteFibre (fun (χ : AddChar G ℂ) g => χ g) (fun χ g => χ (-g)) (negativePowers G r) 0

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed
