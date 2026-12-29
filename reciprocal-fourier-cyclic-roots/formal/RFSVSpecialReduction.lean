module

public import RFSVSpecialQuotient

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial Koszul

variable {k ι : Type*} [Field k] (F H : ι → MvPolynomial ι k) (ε : k)

theorem down_kills :
    equations F H ≤ RingHom.ker ((fixedClass F H ε).comp (down ε)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change fixedClass F H ε (down ε (family F H i)) = 0
  rw [down_family, fixed_row_zero]

/-- Specialization homomorphism from the total family to the fixed coordinate ring. -/
@[expose] noncomputable def readTotal : Total F H →+* Fixed F H ε :=
  Ideal.Quotient.lift _ ((fixedClass F H ε).comp (down ε))
    (fun _ h => RingHom.mem_ker.mp (down_kills F H ε h))

theorem readTotal_mk (r : MvPolynomial ι k[X]) :
    readTotal F H ε (totalClass F H r) = fixedClass F H ε (down ε r) :=
  rfl

theorem readTotal_parameter :
    baseIdeal ε (Total F H) ≤ RingHom.ker (readTotal F H ε) := by
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  change totalClass F H (MvPolynomial.C (X - C ε)) ∈ RingHom.ker (readTotal F H ε)
  rw [RingHom.mem_ker, readTotal_mk, down, MvPolynomial.map_C]
  simp

/-- Map from the parameter fibre to the fixed presentation by coefficient evaluation. -/
noncomputable def readLevel : AtLevel ε (Total F H) →+* Fixed F H ε :=
  Ideal.Quotient.lift _ (readTotal F H ε)
    (fun _ h => RingHom.mem_ker.mp (readTotal_parameter F H ε h))

theorem readLevel_mk (r : MvPolynomial ι k[X]) :
    readLevel F H ε (levelClass F H ε r) = fixedClass F H ε (down ε r) :=
  readTotal_mk F H ε r

theorem up_kills :
    fixedIdeal F H ε ≤ RingHom.ker ((levelClass F H ε).comp up) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change levelClass F H ε (up (fixedRows F H ε i)) = 0
  rw [← down_family, level_fixed,
    levelClass, RingHom.comp_apply, total_family_zero, map_zero]

/-- Map back to the parameter fibre by lifting coefficients as constant polynomials. -/
@[expose] noncomputable def writeLevel : Fixed F H ε →+* AtLevel ε (Total F H) :=
  Ideal.Quotient.lift _ ((levelClass F H ε).comp up)
    (fun _ h => RingHom.mem_ker.mp (up_kills F H ε h))

theorem writeLevel_mk (g : MvPolynomial ι k) :
    writeLevel F H ε (fixedClass F H ε g) = levelClass F H ε (up g) :=
  rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
