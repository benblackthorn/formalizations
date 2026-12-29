module

public import RFSVSpecialCoefficients
public import RFSVZmtFibre

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial Koszul

variable {k ι : Type*} [Field k]

/-- Ideal setting the base variable equal to the selected parameter. -/
noncomputable abbrev baseIdeal (ε : k) (D : Type*) [CommRing D] [Algebra k[X] D] :=
  parameterIdeal (X - C ε) D

/-- Quotient algebra at the selected parameter level. -/
abbrev AtLevel (ε : k) (D : Type*) [CommRing D] [Algebra k[X] D] :=
  D ⧸ baseIdeal ε D

/-- Reduction of an element modulo the parameter ideal. -/
noncomputable abbrev reduceAt (ε : k) (D : Type*) [CommRing D] [Algebra k[X] D] :
    D →+* AtLevel ε D :=
  Ideal.Quotient.mk (baseIdeal ε D)

theorem reduce_parameter (ε : k) (D : Type*) [CommRing D] [Algebra k[X] D] :
    reduceAt ε D (algebraMap k[X] D (X - C ε)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

variable (F H : ι → MvPolynomial ι k) (ε : k)

/-- Coordinate ring of the full polynomial family over the parameter line. -/
abbrev Total := MvPolynomial ι k[X] ⧸ equations F H

/-- Coordinate ring formed directly from the specialized equations. -/
abbrev Fixed := MvPolynomial ι k ⧸ fixedIdeal F H ε

/-- Class of a polynomial in the total family quotient. -/
noncomputable abbrev totalClass : MvPolynomial ι k[X] →+* Total F H :=
  Ideal.Quotient.mk (equations F H)

/-- Class of a polynomial after passage to the chosen parameter fibre. -/
noncomputable abbrev levelClass : MvPolynomial ι k[X] →+* AtLevel ε (Total F H) :=
  (reduceAt ε (Total F H)).comp (totalClass F H)

/-- Class of a polynomial modulo the specialized equations. -/
noncomputable abbrev fixedClass : MvPolynomial ι k →+* Fixed F H ε :=
  Ideal.Quotient.mk (fixedIdeal F H ε)

theorem level_fixed (r : MvPolynomial ι k[X]) :
    levelClass F H ε (up (down ε r)) = levelClass F H ε r :=
  fix_specialization (levelClass F H ε) ε (reduce_parameter ε (Total F H)) r

theorem level_surjective : Function.Surjective (levelClass F H ε) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨r, rfl⟩

theorem total_family_zero (i : ι) : totalClass F H (family F H i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

theorem fixed_row_zero (i : ι) : fixedClass F H ε (fixedRows F H ε i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
