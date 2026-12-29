module

public import RFAffinePatch

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L)
  {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Coordinate form of the projection onto the patch kernel. -/
noncomputable abbrev u (k : P.K) : Dual ℂ E := (P.b.coord k).comp P.proj

omit [Fintype I] [DecidableEq I] in
theorem u_origin (k : P.K) : P.u k P.o = 0 := by
  rw [u, LinearMap.comp_apply, proj_origin, map_zero]

omit [Fintype I] [DecidableEq I] in
theorem u_tangent (i k : P.K) : P.u k (P.b i) = if i = k then 1 else 0 := by
  rw [u, LinearMap.comp_apply, proj_tangent, Basis.coord_apply, Basis.repr_self_apply]

omit [Fintype I] [DecidableEq I] in
theorem extend (D : E →ₗ[ℂ] S) (ho : D P.o = 0) (hb : ∀ k, D (P.b k) = 0) :
    D = 0 := by
  have ht : D.domRestrict P.T = 0 := by
    apply P.b.ext
    intro k
    exact hb k
  apply LinearMap.ext
  intro y
  have hz : D (P.proj y) = 0 := DFunLike.congr_fun ht (P.proj y)
  change D y = 0
  rwa [proj_apply, map_sub, map_smul, ho, smul_zero, sub_zero] at hz

omit [Fintype I] [DecidableEq I] in
theorem coordinates (f : Dual ℂ E) :
    f = f P.o • L P.j + ∑ k, f (P.b k) • P.u k := by
  apply sub_eq_zero.mp
  apply P.extend
  · simp [LinearMap.sum_apply, P.unit, u_origin, smul_eq_mul]
  · intro k
    simp [LinearMap.sum_apply, P.tangent, u_tangent, smul_eq_mul, mul_ite]

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
