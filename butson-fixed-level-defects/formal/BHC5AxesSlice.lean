module

public import BHC5RealAxes
public import BHT4AmbientInverse
public import BHC5GraphChart
public import BHC5ChartSecant

public section

/-! Apply rectification to the ambient inverse germ of the closed
physical matrix subgroup. No separate manifold, chart-volume, smoothness
or translated-Jacobian assumption. -/

noncomputable section
open Filter Set BHP3Rect BHT4Block.Physical
open scoped Topology Matrix.Norms.Operator
namespace Butson.SheetMeasure.LocalVolume.Hilbert

/-- Matrix representation obtained by forgetting the unitary condition. -/
@[expose] def phaseRep : Full →* Space where
  toFun := view
  map_one' := rfl
  map_mul' _ _ := rfl

theorem embedded : Topology.IsEmbedding phaseRep := Topology.IsEmbedding.subtypeVal

theorem faithful (g : Full) (e : phaseRep g = 1) : g = 1 := by
  apply embedded.injective
  rw [map_one, e]

/-- Continuous real-linear evaluation of one complex matrix entry. -/
def entry (i j : Site) : Space →L[ℝ] ℂ :=
  letI : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
  let v : Space →ₗ[ℝ] ℂ :=
    { toFun := fun A : Space => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  v.toContinuousLinearMap

theorem ca (i j : Site) : Continuous fun g => phaseRep g i j :=
  (entry i j).continuous.comp embedded.continuous

variable (H : Subgroup Full)

/-- Restrict the ambient parametrization to the Hilbert space of subgroup directions. -/
def restrict (P : Ambient H) : Slice (Model H) Space (carrier H) where
  mul := mul_mem H
  I := tangent H
  p := read H
  split := split H
  f v := P.param (tangent H v)
  zero := by rw [map_zero, P.zero]
  slope := by
    have dp : HasStrictFDerivAt P.param (ContinuousLinearMap.id ℝ Space) (tangent H 0) := by
      rw [map_zero]
      exact P.dparam
    exact dp.comp 0 (tangent H).hasStrictFDerivAt
  lands v := P.lands _ (tangent_mem H v)
  reach := by
    intro A hA
    have ca : ContinuousAt (fun z => read H (P.coord z)) 1 :=
      (read H).continuous.continuousAt.comp P.dcoord.continuousAt
    have small : ∀ᶠ z in 𝓝 (1 : Space), read H (P.coord z) ∈ A :=
      ca (by simpa only [P.one, map_zero] using hA)
    filter_upwards [small, P.detect, P.right] with z hz he hr
    intro hk
    refine ⟨read H (P.coord z), hz, ?_⟩
    rw [recover H (he.mpr hk), hr]

theorem range : Set.range (phaseRep.comp H.subtype) = carrier H := by
  ext z
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.val, h.property, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩

/-- Differential of the selected matrix entry along the tangent inclusion. -/
def velocity (i j : Site) : Model H →L[ℝ] ℂ := (entry i j).comp (tangent H)

theorem curvature_exact (v : Model H) :
    curvature (chartLinear (velocity H) v) = (1 / 200 : ℝ) * ‖v‖ ^ 2 :=
  coefficient H v

variable [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (Model H)] [BorelSpace (Model H)]

theorem local_chart (hc : IsClosed (carrier H)) :
    ∃ c : Chart (Model H) H, (∀ x ∈ c.U, 0 < c.j x) ∧
      ∀ i j : Site, HasFDerivAt (fun x => phaseRep (c.ψ x : Full) i j)
        (velocity H i j) 0 := by
  let : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
  obtain ⟨P⟩ := ambient_exists H hc
  have ei : Topology.IsEmbedding (phaseRep.comp H.subtype) :=
    embedded.comp (show Topology.IsEmbedding H.subtype from Topology.IsEmbedding.subtypeVal)
  obtain ⟨c, diff, pos, _⟩ := (restrict H P).chart _ ei (range H)
  refine ⟨c, pos, ?_⟩
  intro i j
  exact (entry i j).hasFDerivAt.comp 0 diff

end Butson.SheetMeasure.LocalVolume.Hilbert
end
