module

public import RFT41SliceLift

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

variable (hj : P.j ≠ d) {a : E} (ha : L d a = 1)

theorem undo_slice (p : Point (sliceRows P d) A) :
    slicePoint P d hj ha (sliceNormal P d hj ha p) = p := by
  let q := sliceNormal P d hj ha p
  let z := outWall L d q.z
  let y := -oldForm P d hj q.h a
  have hg : z (L P.j) = 1 := q.gauge
  apply cut_ext P d
  · exact (pack_z P d z q.h y hg).trans (out_in d ha _ (on_slice P d p))
  · exact (pack_y P d z q.h y).trans (forced_slot P d hj ha p).symm

theorem redo_slice (p : Normal (sliced L d) (traceMap L d (L P.j)) (oldW P d hj) A) :
    sliceNormal P d hj ha (slicePoint P d hj ha p) = p := by
  apply normal_unique
  let z := outWall L d p.z
  let y := -oldForm P d hj p.h a
  have hg : z (L P.j) = 1 := p.gauge
  change intoWall d ha (location P (pack P d z p.h y)) = p.z
  rw [pack_z P d _ _ _ hg]
  exact in_out d ha p.z

theorem slice_change {B : Type*} [CommRing B] [Algebra ℂ B] (g : A →ₐ[ℂ] B)
    (p : Point (sliceRows P d) A) :
    changeNormal g (sliceNormal P d hj ha p) =
      sliceNormal P d hj ha (baseChange _ g p) := by
  apply normal_unique
  apply LinearMap.ext
  intro r
  exact (location_change P d p g (extendMap d ha r)).symm

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
