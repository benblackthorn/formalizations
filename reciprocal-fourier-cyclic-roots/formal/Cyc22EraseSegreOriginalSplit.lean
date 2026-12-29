module

public import Cyc22EraseOriginalSplit
public import Cyc22EraseSegreFinalPlane

public section

/- An actual saturated plane, not an isomorphic set of points.
   The projection must also agree with the indicated Segre entries.
   There is no gross-degree or signed-rank premise here. -/
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Scheme (readAll FullSplit original_split)
noncomputable section

variable {q : ℂ}

/-- Principal chart and marked Segre readings satisfying the full splitting conditions. -/
@[expose] def PhysicalSplit (d : Plane) (hq : IsPrimitiveRoot q 22) : Prop :=
  ∃ (r : d.Special q →ₐ[ℂ] Critical q central)
    (p : ↥(roster q) → d.Special q →ₐ[ℂ] ℂ),
    Principal r (d.common q) ∧ compatible d q r ∧
    (∀ k, SegreRead (d.F q) k (p k)) ∧ FullSplit hq r (d.common q) p

theorem physical_split_iff (d : Plane) (hq : IsPrimitiveRoot q 22)
    (rad : Transversality q) (k₀ : ↥(roster q)) (dir : d.charged q) (lit : d.visible q) :
    PhysicalSplit d hq ↔ exposed d q := by
  constructor
  · rintro ⟨r,_,_,same,_⟩
    exact necessary (d := d) (r := r) same
  · intro ex
    let : Module.Finite ℂ (d.Special q) := finite_exposed (d := d) hq rad k₀ dir lit ex
    obtain ⟨r,loc,same⟩ := (interior_iff d hq).mpr ex
    have images := all_images (d := d) hq rad dir lit
    let p := fun k => Classical.choose (images k)
    have marked (k) : SegreRead (d.F q) k (p k) := Classical.choose_spec (images k)
    have closed (k) : p k (d.common q) = 0 := by
      have diag : d.F q 0 0 = d.common q := (d.moving q).equal_diagonal 0
      rw [← diag]
      exact (marked k).diagonal 0
    have joint : Function.Injective (readAll r p) := by
      intro x y eqn
      have e : jointRead d q r p x = jointRead d q r p y := eqn
      exact joint_injective (d := d) (r := r) hq rad k₀ loc p marked e
    exact ⟨r,p,loc,same,marked,original_split hq loc (segre_distinct hq marked) closed joint⟩

theorem split_on_allowed (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) {a : ℂ} (ok : Allowed q a) : PhysicalSplit (finalPlane q a) hq :=
  (physical_split_iff (finalPlane q a) hq rad k₀ (prepared q).1
    (keep_marks (prepared q).2 (-a))).mpr (exposed_final ok)

theorem split_exists (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) : ∃ a : ℂ, Allowed q a ∧ PhysicalSplit (finalPlane q a) hq := by
  obtain ⟨a,ok⟩ := allowed_exists hq rad k₀
  exact ⟨a,ok,split_on_allowed hq rad k₀ ok⟩

end
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
