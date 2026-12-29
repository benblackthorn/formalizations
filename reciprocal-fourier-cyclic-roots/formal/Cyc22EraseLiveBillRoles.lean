module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

/- Detached reading of the two labelled product-one lengths.
   No imports from either proof, no witness, no primitive root. -/
namespace RF.CyclicRootRoles
open scoped BigOperators Classical

/-- Ideal of the product-one and cyclic interval-sum relations at order fourteen. -/
@[expose] noncomputable def relations14 : Ideal (MvPolynomial (ZMod 14) ℂ) :=
  Ideal.span {f : MvPolynomial (ZMod 14) ℂ |
    f = (∏ i : ZMod 14, MvPolynomial.X i) - 1 ∨
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 13 ∧
      f = ∑ i : ZMod 14, ∏ a ∈ Finset.range h, MvPolynomial.X (i + (a : ZMod 14))}

/-- Ideal of the product-one and cyclic interval-sum relations at order twenty-two. -/
@[expose] noncomputable def relations22 : Ideal (MvPolynomial (ZMod 22) ℂ) :=
  Ideal.span {f : MvPolynomial (ZMod 22) ℂ |
    f = (∏ i : ZMod 22, MvPolynomial.X i) - 1 ∨
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 21 ∧
      f = ∑ i : ZMod 22, ∏ a ∈ Finset.range h, MvPolynomial.X (i + (a : ZMod 22))}

/-- Complex coordinate ring of the cyclic fourteen-root scheme. -/
abbrev Ring14 := MvPolynomial (ZMod 14) ℂ ⧸ relations14
/-- Complex coordinate ring of the cyclic twenty-two-root scheme. -/
abbrev Ring22 := MvPolynomial (ZMod 22) ℂ ⧸ relations22

/-- Finite-dimensionality and specified complex dimension of the cyclic fourteen-root ring. -/
abbrev Length14 (a : ℕ) : Prop :=
  Module.Finite ℂ Ring14 ∧ Module.finrank ℂ Ring14 = a

/-- Finite-dimensionality and specified complex dimension of the cyclic twenty-two-root ring. -/
abbrev Length22 (b : ℕ) : Prop :=
  Module.Finite ℂ Ring22 ∧ Module.finrank ℂ Ring22 = b

/-- Joint assertion of the two prescribed cyclic-root scheme lengths. -/
abbrev Demand (a b : ℕ) : Prop := Length14 a ∧ Length22 b

/-- Scheme lengths 8464344 at fourteen and 495304294056 at twenty-two. -/
abbrev PrintedLengths : Prop := Demand 8464344 495304294056

end RF.CyclicRootRoles
