module

public import Cyc22L198Forms
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic

public section

/- The two literal presentations; indices in ℤ/22. No master-function
   theorem, rank count or geometric comparison is used in this cut. -/
noncomputable section
namespace Cyc22.LengthInterface

export RF.CyclicRootRoles.At22 (G)
/-- Nonzero coordinate indices after deconing at the origin. -/
abbrev Off := {i : G // i ≠ 0}
/-- Nonzero coordinate labels together with all Fourier labels. -/
abbrev Label := Off ⊕ G
/-- Coefficient-valued weights on the deconed label set. -/
abbrev Weight (K : Type) := Label → K

/-- Fourier entry at the product of two cyclic indices. -/
@[expose] def coeff (q : ℂ) (j i : G) : ℂ := q ^ (j.val * i.val)

/-- Central deconed weights negative on coordinates and positive on frequencies. -/
@[expose] def central : Weight ℂ := Sum.elim (fun _ => -1) (fun _ => 1)

-- Three families of variables: X, its reciprocal, and the reciprocal of FX.
/-- Variable labels for positions, coordinate inverses and Fourier inverses. -/
abbrev Slot := G ⊕ (G ⊕ G)
/-- Polynomial algebra on the three families of critical chart variables. -/
abbrev ChartPoly (K : Type) [Field K] := MvPolynomial Slot K
/-- Indices for normalization, two inverse relations and the off-origin equations. -/
abbrev Rel := Unit ⊕ (G ⊕ (G ⊕ Off))

section Chart
variable {K : Type} [Field K]
/-- Position indeterminate in the product-one critical chart. -/
@[expose] def x (i : G) : ChartPoly K := MvPolynomial.X (.inl i)
/-- Inverse coordinate indeterminate at the specified site. -/
@[expose] def dx (i : G) : ChartPoly K := MvPolynomial.X (.inr (.inl i))
/-- Inverse Fourier indeterminate at the specified frequency. -/
@[expose] def ty (j : G) : ChartPoly K := MvPolynomial.X (.inr (.inr j))
/-- Linear Fourier polynomial in the position indeterminates. -/
@[expose] def fourier (q : K) (j : G) : ChartPoly K :=
  ∑ i : G, MvPolynomial.C (q ^ (j.val * i.val)) * x i

/-- Defining equations of the deconed critical chart at a chosen weight. -/
@[expose] def chartRel (q : K) (w : Weight K) : Rel → ChartPoly K
  | .inl _ => x 0 - 1
  | .inr (.inl i) => x i * dx i - 1
  | .inr (.inr (.inl j)) => fourier q j * ty j - 1
  | .inr (.inr (.inr i)) =>
      MvPolynomial.C (w (.inl i)) * dx i.val +
        ∑ j : G, MvPolynomial.C (w (.inr j) * q ^ (j.val * i.val.val)) * ty j

/-- Quotient algebra by all critical chart relations. -/
abbrev Critical (q : K) (w : Weight K) :=
  ChartPoly K ⧸ Ideal.span (Set.range (chartRel q w))
end Chart

/-- Complex polynomial ring in the twenty-two cyclic word entries. -/
abbrev WordPoly := MvPolynomial G ℂ
/-- Product-one relation at zero and cyclic interval sum at each other index. -/
@[expose] def wordRel (k : G) : WordPoly :=
  if k = 0 then (∏ i : G, (MvPolynomial.X i : WordPoly)) - 1
  else ∑ i : G, ∏ a ∈ Finset.range k.val, (MvPolynomial.X (i + (a : G)) : WordPoly)

/-- Quotient by the product-one and all shorter cyclic interval relations. -/
abbrev ProductOne := WordPoly ⧸ Ideal.span (Set.range wordRel)

end Cyc22.LengthInterface
end
