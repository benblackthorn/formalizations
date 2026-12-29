module

public import Cyc22EraseSegreJointRead

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {q : ℂ}

/-- Avoid a root of the reference in C itself, not a root of g
    in the as yet unpriced section. The new coefficient is -a. -/
@[expose] def Allowed (q a : ℂ) : Prop :=
  a ≠ 0 ∧ ∃ P : Polynomial ℂ, P.Monic ∧
    Polynomial.aeval (value (chosen q) q) P = 0 ∧ Polynomial.aeval a P ≠ 0

theorem allowed_exists (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) : ∃ a : ℂ, Allowed q a := by
  let : Module.Finite ℂ (Critical q central) := finite_critical hq rad k₀
  obtain ⟨P,a,mon,ann,na,nz⟩ := avoid_value (value (chosen q) q)
  exact ⟨a,na,P,mon,ann,nz⟩

/-- Chosen plane with the origin coefficient decreased by the specified scalar. -/
@[expose] def finalPlane (q a : ℂ) := shifted (chosen q) (-a)

theorem exposed_final {a : ℂ} (ok : Allowed q a) : exposed (finalPlane q a) q := by
  obtain ⟨_,P,_,ann,nz⟩ := ok
  let z := value (finalPlane q a) q
  have h : specialize z (value (shifted (chosen q) (-a)) q) = 0 := parameter_zero z
  rw [shifted_value,map_add,(specialize z).commutes,map_neg,← sub_eq_add_neg] at h
  exact invert_from_fibre z (kill_at ann nz (specialize z) (sub_eq_zero.mp h))

theorem final_data (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) {a : ℂ} (ok : Allowed q a) :
    (finalPlane q a).charged q ∧ (finalPlane q a).visible q ∧
    exposed (finalPlane q a) q ∧ Module.Finite ℂ ((finalPlane q a).Special q) := by
  have dir : (finalPlane q a).charged q := (prepared q).1
  have lit : (finalPlane q a).visible q := keep_marks (prepared q).2 (-a)
  have ex := exposed_final ok
  exact ⟨dir,lit,ex,finite_exposed (d := finalPlane q a) hq rad k₀ dir lit ex⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
