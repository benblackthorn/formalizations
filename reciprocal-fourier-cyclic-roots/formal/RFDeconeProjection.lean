module

public import RFDeconePoint

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Projection removing the incident and distinguished direction components. -/
noncomputable abbrev transverse : E →ₗ[ℂ] P.T :=
  (LinearMap.id - P.α.smulRight P.u - (D.row P.a).smulRight P.v).codRestrict P.T (by
    intro y
    constructor
    · change P.α (y - P.α y • P.u - D.row P.a y • P.v) = 0
      rw [map_sub, map_sub, map_smul, map_smul, P.unit, P.gauge, smul_eq_mul, mul_one,
        sub_self, smul_zero, sub_self]
    · change D.row P.a (y - P.α y • P.u - D.row P.a y • P.v) = 0
      rw [map_sub, map_sub, map_smul, map_smul, P.origin _ P.anchor,
        P.direction _ P.anchor, smul_zero, sub_zero, smul_eq_mul, mul_one, sub_self])

theorem transverse_apply (y : E) :
    (transverse P y : E) = y - P.α y • P.u - D.row P.a y • P.v := rfl

theorem transverse_u : transverse P P.u = 0 := by
  apply Subtype.ext
  change (transverse P P.u : E) = 0
  rw [transverse_apply, P.unit, P.origin _ P.anchor, one_smul, zero_smul, sub_self,
    sub_zero]

theorem transverse_v : transverse P P.v = 0 := by
  apply Subtype.ext
  change (transverse P P.v : E) = 0
  rw [transverse_apply, P.gauge, P.direction _ P.anchor, zero_smul, one_smul, sub_zero,
    sub_self]

theorem transverse_t (y : P.T) : transverse P y = y := by
  apply Subtype.ext
  rw [transverse_apply, P.tangent_gauge, P.tangent_anchor, zero_smul, zero_smul,
    sub_zero, sub_zero]

/-- Tangent coordinate after the transverse projection. -/
noncomputable abbrev readCoord (k : ι) : Module.Dual ℂ E :=
  (b.coord k).comp (transverse P)

omit [Fintype ι] in
theorem coord_u (k : ι) : readCoord P b k P.u = 0 := by
  rw [readCoord, LinearMap.comp_apply, transverse_u, map_zero]

omit [Fintype ι] in
theorem coord_v (k : ι) : readCoord P b k P.v = 0 := by
  rw [readCoord, LinearMap.comp_apply, transverse_v, map_zero]

omit [Fintype ι] in
theorem coord_basis [DecidableEq ι] (j k : ι) :
    readCoord P b k (b j) = if j = k then 1 else 0 := by
  rw [readCoord, LinearMap.comp_apply, transverse_t, Module.Basis.coord_apply,
    Module.Basis.repr_self_apply]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
