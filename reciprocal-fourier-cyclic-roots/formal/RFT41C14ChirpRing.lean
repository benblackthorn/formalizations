module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import RFT41C14ChirpDifference
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

/- The 42 variables remain labelled even at the gauge address.
   No radical, reducedness or identification with an outside ring. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Chirp.Isolate
open RF.T41.RootSlots
open scoped BigOperators

/-- Separate slots for time values, time inverses and frequency inverses. -/
abbrev Slot := Key ⊕ (Key ⊕ Key)
/-- Complex polynomial ring on the three groups of chirp variables. -/
abbrev Polys := MvPolynomial Slot ℂ

variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- Chirp isolation equations evaluated at a joint assignment. -/
@[expose] def rows (q : ℂ) (z : Slot → R) : Row keep → R :=
  equation keep q (fun i => z (.inl i)) (fun i => z (.inr (.inl i)))
    (fun j => z (.inr (.inr j)))

theorem rows_map (q : ℂ) (φ : R →ₐ[ℂ] S) (z : Slot → R) (r : Row keep) :
    φ (rows q z r) = rows q (φ ∘ z) r := by
  cases r <;> simp only [rows,equation,frequency,tangent,map_sub,map_mul,
    map_one,map_sum,φ.commutes,Function.comp_apply]

/-- Chirp isolation equations as polynomials. -/
@[expose] def polynomials (q : ℂ) : Row keep → Polys := rows q MvPolynomial.X
/-- Ideal of the chirp isolation polynomials. -/
@[expose] def relations (q : ℂ) : Ideal Polys := Ideal.span (Set.range (polynomials q))
/-- Algebra of the normalized time and frequency inverse system. -/
abbrev Carrier (q : ℂ) := Polys ⧸ relations q
/-- Quotient map onto the chirp isolation algebra. -/
abbrev project (q : ℂ) : Polys →ₐ[ℂ] Carrier q := Ideal.Quotient.mkₐ ℂ (relations q)
/-- Class of a variable in the chirp isolation algebra. -/
@[expose] def slot (q : ℂ) : Slot → Carrier q := project q ∘ MvPolynomial.X
/-- Universal time coordinate in the chirp isolation algebra. -/
@[expose] def X (q : ℂ) (i : Key) := slot q (.inl i)
/-- Universal reciprocal time coordinate in the chirp isolation algebra. -/
@[expose] def Y (q : ℂ) (i : Key) := slot q (.inr (.inl i))
/-- Universal inverse frequency coordinate in the chirp isolation algebra. -/
@[expose] def T (q : ℂ) (j : Key) := slot q (.inr (.inr j))

theorem universal (q : ℂ) : Solution q (X q) (Y q) (T q) := by
  apply equations.mpr
  intro r
  change rows q (project q ∘ MvPolynomial.X) r = 0
  rw [← rows_map]
  change Ideal.Quotient.mk (relations q) (polynomials q r) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨r,rfl⟩)

variable {ρ : ℂ}

end RF.T41.Fourteen.PhysicalLength.Chirp.Isolate
