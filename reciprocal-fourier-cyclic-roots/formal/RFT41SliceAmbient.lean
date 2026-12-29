module

public import RFT41SliceWall

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

variable {a : E} (ha : L d a = 1)

/-- Transfer an ambient functional to the wall using extension of forms. -/
noncomputable abbrev intoWall (ha : L d a = 1) (z : Ambient E A) :
    Ambient (Wall L d) A := z.comp (extendMap d ha)

/-- Extend a wall functional by precomposing with restriction of forms. -/
noncomputable abbrev outWall (L : I → Dual ℂ E) (d : I)
    (z : Ambient (Wall L d) A) : Ambient E A := z.comp (traceMap L d)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem out_vanish (z : Ambient (Wall L d) A) : outWall L d z (L d) = 0 := by
  change z (traceMap L d (L d)) = 0
  rw [trace_new, map_zero]

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem into_read (z : Ambient E A) (hz : z (L d) = 0) (f : Dual ℂ E) :
    intoWall d ha z (traceMap L d f) = z f := by
  change z (extendMap d ha (traceMap L d f)) = z f
  rw [extend_trace, map_sub, map_smul, hz, smul_zero, sub_zero]

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem out_in (z : Ambient E A) (hz : z (L d) = 0) :
    outWall L d (intoWall d ha z) = z :=
  LinearMap.ext (into_read d ha z hz)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem in_out (z : Ambient (Wall L d) A) : intoWall d ha (outWall L d z) = z := by
  apply LinearMap.ext
  intro f
  change z (traceMap L d (extendMap d ha f)) = z f
  rw [trace_extend]

omit [FiniteDimensional ℂ E] in
theorem sliced_form (w : Old d → ℂ) (h : Old d → A) (x : Wall L d) :
    form (sliced L d) w h x = form (old L d) w h (x : E) := by
  rw [form_apply, form_apply]; rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
