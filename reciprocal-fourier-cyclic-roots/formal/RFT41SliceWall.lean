module

public import RFT41CutErasure

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Hyperplane cut out by the distinguished form. -/
noncomputable abbrev Wall (L : I → Dual ℂ E) (d : I) := LinearMap.ker (L d)

/-- Linear restriction of ambient forms to the distinguished hyperplane. -/
noncomputable abbrev traceMap (L : I → Dual ℂ E) (d : I) :
    Dual ℂ E →ₗ[ℂ] Dual ℂ (Wall L d) where
  toFun f := f.domRestrict (Wall L d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Retained forms restricted to the distinguished hyperplane. -/
noncomputable abbrev sliced (L : I → Dual ℂ E) (d : I) (i : Old d) :=
  traceMap L d (old L d i)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem trace_new : traceMap L d (L d) = 0 := by
  apply LinearMap.ext
  exact fun x => x.property

variable {a : E} (ha : L d a = 1)

/-- Projection onto the wall along the normalized transverse vector. -/
noncomputable abbrev projWall (ha : L d a = 1) : E →ₗ[ℂ] Wall L d :=
  (LinearMap.id - (L d).smulRight a).codRestrict (Wall L d) (by
    intro x
    change L d (x - L d x • a) = 0
    rw [map_sub, map_smul, ha, smul_eq_mul, mul_one, sub_self])

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem proj_apply (x : E) : (projWall d ha x : E) = x - L d x • a := rfl

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem proj_on_wall (x : Wall L d) : projWall d ha x = x := by
  apply Subtype.ext
  rw [proj_apply, show L d x = 0 from x.property, zero_smul, sub_zero]

/-- Extension of wall forms by composition with the chosen projection. -/
noncomputable abbrev extendMap (ha : L d a = 1) :
    Dual ℂ (Wall L d) →ₗ[ℂ] Dual ℂ E where
  toFun f := f.comp (projWall d ha)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem trace_extend (f : Dual ℂ (Wall L d)) : traceMap L d (extendMap d ha f) = f := by
  apply LinearMap.ext
  intro x
  change f (projWall d ha x) = f x
  rw [proj_on_wall]

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem extend_trace (f : Dual ℂ E) : extendMap d ha (traceMap L d f) = f - f a • L d := by
  apply LinearMap.ext
  intro x
  change f (projWall d ha x) = f x - f a * L d x
  rw [proj_apply, map_sub, map_smul, smul_eq_mul, mul_comm]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
