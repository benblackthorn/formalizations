module

public import Order25PrintedPrimaryCycleDimensionStatement
public import Order25ScalarCycleSums
public import Order25WeightedOrbitNullity

/-! Restrict to cycles and assemble the component solutions into a fixed vector. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct

open _root_.Order25.ScalarCycleSums (Cycle cycleLabel cycleLabel_eq_iff)
open LegendrePairs.Order25.WeightedOrbit (Solutions)

variable (p : Equiv.Perm Grid) (π : ProfileData.Directions) (D : PhaseTable)

/-- The equations on the original grid. The index is a labelled site,
not a cycle length, an eigenvalue or a chosen spectral multiplicity. -/
abbrev Global :=
  Solutions p (fun z => phase (primaryFrequencyGain π D z))

/-- Fixed points of the permutation give singleton factors too. -/
abbrev Parts :=
  (c : Cycle p) → ↥(primaryCycleFixed p π D c.out)

private theorem parts_iff (c : Cycle p) (v : PrimaryCycleSites p c.out → ℂ) :
    v ∈ primaryCycleFixed p π D c.out ↔
      ∀ y : PrimaryCycleSites p c.out,
        v y = phase (primaryFrequencyGain π D y.val) *
          v ⟨p y.val,y.property.apply_right⟩ := by
  let U := Solutions
    (fun y : PrimaryCycleSites p c.out =>
      (⟨p y.val,y.property.apply_right⟩ : PrimaryCycleSites p c.out))
    (fun y => phase (primaryFrequencyGain π D y.val))
  change v ∈ Submodule.span ℂ (U : Set (PrimaryCycleSites p c.out → ℂ)) ↔ _
  rw [Submodule.span_eq]; rfl

private theorem index_of_site (c : Cycle p) (y : PrimaryCycleSites p c.out) :
    cycleLabel p y.val = c :=
  ((cycleLabel_eq_iff p c.out y.val).mpr y.property).symm.trans (Quotient.out_eq c)

private theorem site_of_index (c : Cycle p) (i : Grid) (h : cycleLabel p i = c) :
    p.SameCycle c.out i :=
  (cycleLabel_eq_iff p c.out i).mp ((Quotient.out_eq c).trans h.symm)

private def cut (v : Global p π D) : Parts p π D :=
  fun c => ⟨fun y => v.val y.val, (parts_iff p π D c _).mpr (fun y => v.property y.val)⟩

private def stitch (u : Parts p π D) (i : Grid) : ℂ :=
  (u (cycleLabel p i)).val ⟨i,site_of_index p _ i rfl⟩

/-- Dependent readback on the very same class. No identification of
different orbits having the same length or charge is involved. -/
private theorem stitch_read (u : Parts p π D) (c : Cycle p)
    (y : PrimaryCycleSites p c.out) : stitch p π D u y.val = (u c).val y := by
  have aux (i : Grid) (b : Cycle p) (h : cycleLabel p i = b) :
      stitch p π D u i = (u b).val ⟨i,site_of_index p b i h⟩ := by
    subst b
    rfl
  exact aux y.val c (index_of_site p c y)

private def glue (u : Parts p π D) : Global p π D := by
  refine ⟨stitch p π D u, ?_⟩
  intro i
  let c := cycleLabel p i
  let y : PrimaryCycleSites p c.out := ⟨i,site_of_index p c i rfl⟩
  let z : PrimaryCycleSites p c.out := ⟨p y.val,y.property.apply_right⟩
  have eqn := (parts_iff p π D c _).mp (u c).property y
  change stitch p π D u y.val =
    phase (primaryFrequencyGain π D y.val) * stitch p π D u z.val
  exact (stitch_read p π D u c y).trans
    (eqn.trans (congrArg (fun t => phase (primaryFrequencyGain π D y.val) * t)
      (stitch_read p π D u c z).symm))

/-- Restriction and reassembly are inverse linear maps. Every coordinate
is used once, including all returning edges of all cycles. -/
def decomposeCycles : ↥(Global p π D) ≃ₗ[ℂ] Parts p π D where
  toFun := cut p π D
  invFun := glue p π D
  left_inv v := by
    apply Subtype.ext
    funext i
    rfl
  right_inv u := by
    funext c
    apply Subtype.ext
    funext y
    exact stitch_read p π D u c y
  map_add' v w := by
    funext c
    apply Subtype.ext
    funext y
    rfl
  map_smul' a v := by
    funext c
    apply Subtype.ext
    funext y
    rfl

end LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct
end
