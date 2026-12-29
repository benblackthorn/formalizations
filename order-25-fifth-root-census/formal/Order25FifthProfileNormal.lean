module

public import Order25FifthProfileChart
import Order25FifthProfileLaw
import Order25LinesClasses
import Order25LinesExtract
import Order25RowFactor
import Order25OverlapPhysical
import Order25UnionTranspose
import Order25UnionTransport

public section

/- The direction normalizer uses precisely the common class of the five output lines.
   There is no row-arm conclusion for the column-only sector. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

open scoped Classical
open LegendrePairs.Order25.Lines (Decodes)
open LegendrePairs.Order25.Lines.Orbit (by_read)
open Order25.RowIncidence.Geometry (Aff normal line_iff)
open Order25.RowIncidence.Physical (original arm_iff ordinary_flip)


theorem all_panels (π : Directions) (D : Offsets) : row (panel π D) := by
  rw [panel_table]
  exact (LegendrePairs.Order25.Lines.Orbit.realizeChart (chart π D)).property

theorem placed {H : Square} {π : Directions} {D : Offsets}
    (d : Decodes H (chart π D)) {σ : Directions} {E : Offsets} :
    ordinary H (panel σ E) ↔ ordinary (panel π D) (panel σ E) :=
  (by_read d (ordered σ E)).trans (classes π σ D E).symm

theorem read_chart {H : Square} (h : butson H) (r : translates H) :
    ∃ π D, Decodes H (chart π D) := by
  obtain ⟨B,d⟩ := LegendrePairs.Order25.Lines.extract (H := H) h r
  exact ⟨B.π,fun s k => B.D k s,d⟩

private theorem reachable_plain (π : Directions) (n : ∀ k, normal (π k) = normal (π 0)) :
    sameProfile π plain := by
  let r := (π 0).symm
  let g : Actor := (r,⟨1,by decide⟩,0)
  have coeff (k : F) : ∃ a : Aff,
      _root_.Order25.RowIncidence.Geometry.act a (π k) = π 0 :=
    ((line_iff (π 0) (π k)).mp (n k).symm).exists
  let a := fun k => Classical.choose (coeff k)
  refine ⟨g,fun k => (a k).1.val,fun k => (a k).2,fun k => (a k).1.property,?_⟩
  intro k s
  have h : _root_.Order25.RowIncidence.Geometry.act (a k) (π k) = π 0 :=
    Classical.choose_spec (coeff k)
  have d : (a k).1.val * π k (r s) + (a k).2 = π 0 (r s) :=
    congrArg (fun p : Equiv.Perm F => p (r s)) h
  change s = (a k).1.val * π (1*k+0) (r s) + (a k).2
  rw [one_mul,add_zero]
  exact ((π 0).apply_symm_apply s).symm.trans d.symm

/-- The two printed arm tests together with their original row decoder. -/
theorem normal_with_decoder :
    (∀ H : Square, butson H →
      (translates H ↔ ∃ π D, ordinary H (panel π D)) ∧
      (translates H ∧ translates (turn H) ↔ ∃ D, ordinary H (panel plain D))) ∧
    (∀ H : Square, butson H → translates H → ∃ π D, Decodes H (chart π D)) := by
  refine ⟨?_,fun H h r => read_chart h r⟩
  intro H h
  constructor
  · constructor
    · intro a
      obtain ⟨π,D,d⟩ := read_chart h a
      exact ⟨π,D,(placed d).mpr (self π D)⟩
    · rintro ⟨π,D,m⟩
      exact (arm_iff (H := H) (G := panel π D) m).mpr (original (ordered π D)).1
  · constructor
    · rintro ⟨a,c⟩
      obtain ⟨π,D,d⟩ := read_chart h a
      have n : ∀ k, normal (π k) = normal (π 0) := (original d).2.mp c
      obtain ⟨E,q⟩ := (profile_read π plain).mp (reachable_plain π n) D
      exact ⟨E,(placed d).mpr q⟩
    · rintro ⟨D,m⟩
      have p := original (ordered plain D)
      have col := p.2.mpr (fun _ => rfl)
      exact ⟨(arm_iff (H := H) (G := panel plain D) m).mpr p.1,
        (arm_iff (ordinary_flip (H := H) (G := panel plain D) m)).mpr col⟩

theorem normal_form : normalClaim := normal_with_decoder.1

end LegendrePairs.Order25.FifthCensus.ProfileData
end
