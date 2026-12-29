module

public import RFT41SliceNormal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

variable (hj : P.j ≠ d) {a : E} (ha : L d a = 1)

include ha in
omit [FiniteDimensional ℂ E] in
theorem complete (p : Normal (sliced L d) (traceMap L d (L P.j)) (oldW P d hj) A) :
    adjusted P d hj p.h (-oldForm P d hj p.h a) = 0 := by
  apply LinearMap.ext
  intro x
  let w := oldForm P d hj p.h
  have h : w (projWall d ha x) = 0 := by
    exact (sliced_form (L := L) d (oldW P d hj) p.h (projWall d ha x)).symm.trans
      (DFunLike.congr_fun p.critical (projWall d ha x))
  rw [proj_apply, map_sub, map_smul] at h
  rw [adjusted_apply, smul_neg, ← sub_eq_add_neg, LinearMap.zero_apply]
  exact h

/-- Construct a slice root by restoring the missing inverse slot. -/
noncomputable abbrev slicePoint (ha : L d a = 1)
    (p : Normal (sliced L d) (traceMap L d (L P.j)) (oldW P d hj) A) :
    Point (sliceRows P d) A := by
  let z := outWall L d p.z
  let y := -oldForm P d hj p.h a
  have hg : z (L P.j) = 1 := p.gauge
  refine ⟨pack P d z p.h y, assemble P d hj (pole P d) z p.h y hg
    p.reciprocal (complete P d hj ha p) ?_⟩
  rw [read_pole]
  change location P (pack P d z p.h y) (L d) = 0
  rw [pack_z P d _ _ _ hg]
  exact out_vanish d p.z

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
