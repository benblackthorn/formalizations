module

public import Cyc22EraseSegreBridge

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {q : ℂ} {D : Plane}

/-- Closure of the plane family with respect to the radial coordinate. -/
abbrev Track (d : Plane) (q : ℂ) := Closure (d.family q).g

theorem patch_unit (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (lit : D.visible q) (ex : exposed D q) (d : Plane) :
    ∃ v : d.Special q, v * reference (d.F q) D.coeff = 1 := by
  let L := reference (d.F q) D.coeff
  by_contra no
  have proper : (1 : d.Special q) ∉ parameterIdeal L := by
    intro h
    have hz : specialize L 1 = 0 := (special_zero L 1).mpr h
    rw [map_one] at hz
    exact no (invert_from_fibre L hz)
  obtain ⟨p,dead⟩ := time_point d hq (parameterIdeal L) proper
  have zero : p L = 0 := dead L ((special_zero L L).mp (parameter_zero L))
  by_cases off : p (d.common q) = 0
  · obtain ⟨k,seen,_⟩ := isolate hq rad k₀ d p off
    exact lit_at_mark (d := d) lit p seen zero
  · exact lit_inside (d := d) ex p off zero

/-- An identity in the saturated MOVING ring, before s is set to zero. -/
theorem patch_lift (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (lit : D.visible q) (ex : exposed D q) (d : Plane) :
    ∃ A B : Track d q, 1 = A * reference (d.moving q).F D.coeff +
      (d.moving q).s * B := by
  let s := (d.moving q).s
  let L := reference (d.moving q).F D.coeff
  obtain ⟨v,hv⟩ := patch_unit hq rad k₀ lit ex d
  let A := repSpecial s v
  have eqn : specialize s L = reference (d.F q) D.coeff := by
    unfold L
    rw [read_ref]
  have hz : specialize s (1-A*L) = 0 := by
    rw [map_sub,map_one,map_mul,eqn]
    change 1 - specialize s (repSpecial s v) * reference (d.F q) D.coeff = 0
    rw [repSpecial_eq,hv,sub_self]
  obtain ⟨B,hB⟩ := multiple_of_zero s (1-A*L) hz
  refine ⟨A,B,?_⟩
  change 1 = A*L + s*B
  rw [← hB]
  ring

theorem every_pivot (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) {a : ℂ} (ok : Allowed q a) (z : Index) :
    ∃ A B : Track (coordinate z) q,
      1 = A * reference ((coordinate z).moving q).F (finalPlane q a).coeff +
        ((coordinate z).moving q).s * B :=
  patch_lift hq rad k₀ (keep_marks (prepared q).2 (-a)) (exposed_final ok) (coordinate z)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
