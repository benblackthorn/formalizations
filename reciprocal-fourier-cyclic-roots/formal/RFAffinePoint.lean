module

public import RFAffineCoordinates

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L)
  {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Ambient evaluation functional reconstructed from the affine coordinates. -/
noncomputable abbrev atCoords (x : P.K → S) : Ambient E S :=
  atom P.o 1 + ∑ k, atom (P.b k : E) (x k)

omit [Fintype I] [DecidableEq I] in
theorem at_apply (x : P.K → S) (f : Dual ℂ E) :
    P.atCoords x f = algebraMap ℂ S (f P.o) + ∑ k, f (P.b k) • x k := by
  rw [atCoords, LinearMap.add_apply, LinearMap.sum_apply, atom_apply]
  simp only [atom_apply, Algebra.smul_def, mul_one]

omit [Fintype I] [DecidableEq I] in
theorem at_gauge (x : P.K → S) : P.atCoords x (L P.j) = 1 := by
  simp only [at_apply, P.unit, P.tangent, zero_smul, Finset.sum_const_zero,
    add_zero, map_one]

omit [Fintype I] [DecidableEq I] in
theorem at_coord (x : P.K → S) (k : P.K) : P.atCoords x (P.u k) = x k := by
  simp [u_origin, u_tangent, ite_smul]

omit [Fintype I] [DecidableEq I] in
theorem at_read (z : Ambient E S) (h : z (L P.j) = 1) :
    P.atCoords (fun k => z (P.u k)) = z := by
  apply LinearMap.ext
  intro f
  have e := congrArg z (P.coordinates f)
  rw [map_add, map_smul, h, map_sum] at e
  refine Eq.trans ?_ e.symm
  rw [at_apply]
  simp only [map_smul, Algebra.smul_def, mul_one]

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
