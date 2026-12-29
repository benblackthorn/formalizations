module

public import RFFibreClosedPoints
import Mathlib.Topology.Algebra.Monoid

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w : I → ℂ} {R : Finset I} (A : Entry L w R)
  (P : Patch L) (η : I → ℂ) (ht : ∑ i, η i = 0) (hr : ∑ i ∈ R, η i ≠ 0)

/-- The projection to projective space is represented by this
continuous map, including at the marked exceptional point. -/
noncomputable abbrev ambientPoint (v : Idx A → ℂ) : E :=
  A.P.chart (radial v) (tangent A.P (basisAt A) (coords v))

theorem ambient_centre : ambientPoint A (centre A) = A.P.u := by
  change A.P.u + (0 : ℂ) • _ = A.P.u
  rw [zero_smul, add_zero]

theorem ambient_continuous : Continuous (ambientPoint A) := by
  have ht : Continuous (fun v : Idx A → ℂ => tangent A.P (basisAt A) (coords v)) := by
    unfold tangent
    apply continuous_finsetSum
    intro k _
    have hc : Continuous (fun v : Idx A → ℂ => coords v k) :=
      continuous_apply (Sum.inr (Sum.inl k))
    exact hc.smul continuous_const
  have hs : Continuous (fun v : Idx A → ℂ => radial v) := continuous_apply (Sum.inl false)
  exact continuous_const.add (hs.smul (continuous_const.add (continuous_subtypeVal.comp ht)))

theorem ambient_original (q : Point (chartSystem A η) ℂ) (g : Dual ℂ E)
    (hd : ∑ i ∈ A.D.R, η i ≠ 0) :
    g (ambientPoint A q.val) =
      (movingEquiv A.P (basisAt A) η hd ht ℂ (movingPoint A η ℂ q)).z g := by
  rw [moving_z, Algebra.algebraMap_self, RingHom.id_apply]
  rw [ambientPoint, Frame.chart, Frame.dir, map_add, map_smul, map_add, tangent_apply,
    smul_eq_mul]; rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
