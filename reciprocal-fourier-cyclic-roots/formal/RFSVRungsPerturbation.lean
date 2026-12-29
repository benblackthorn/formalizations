module

public import RFSVRungsFamily
public import RFSVRungsFree

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

open Polynomial

variable {k ι : Type*} [Field k] [Fintype ι]

/-- The remaining isolation input for the literal polynomial family. -/
@[expose] def specialIsolated (F H : ι → MvPolynomial ι k) (p : ι → k)
    (hp : ∀ i, MvPolynomial.eval p (F i) = 0) : Prop :=
  isolatedFibre (k := k) (B := MvPolynomial ι k[X] ⧸ equations F H) (specialPoint F H p hp)

omit [Fintype ι] in
theorem specialIsolated_iff (F H : ι → MvPolynomial ι k) (p : ι → k)
    (hp : ∀ i, MvPolynomial.eval p (F i) = 0) :
    specialIsolated F H p hp ↔
      isolatedFibre (k := k) (B := MvPolynomial ι k[X] ⧸ equations F H)
        (specialPoint F H p hp) := Iff.rfl

theorem perturbation_free_model (F H : ι → MvPolynomial ι k) (p : ι → k)
    (hp : ∀ i, MvPolynomial.eval p (F i) = 0) (hiso : specialIsolated F H p hp) :
    Nonempty (FreePrincipalModel k[X] (A := MvPolynomial ι k[X] ⧸ equations F H)
      (specialPoint F H p hp).asIdeal) := by
  refine square_free_principal_model (family F H) (equations F H) rfl
    (specialPoint F H p hp) p ?_ ?_ hiso
  · intro f
    rw [IsScalarTower.algebraMap_apply k[X] (MvPolynomial ι k[X])
      (MvPolynomial ι k[X] ⧸ equations F H), Ideal.Quotient.algebraMap_eq,
      MvPolynomial.algebraMap_eq, special_mem]
    simp [atParameter]
  · intro i
    rw [special_mem]
    rw [translated, map_sub]
    simp [atParameter]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
