module

public import Cyc22EraseSegreCompareRead

public section

/- Original labelled saturated section versus one weighted fibre.
   H stores the negative product; the two inverse families are distinct. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

/-- Parameter of the final plane translated by the selected scalar. -/
abbrev cut (q a t : ℂ) := FibreBasis.translated (Pencil.sheetAt q a).s t
/-- Fibre of the final plane at the translated parameter. -/
abbrev Port (q a t : ℂ) := Fibre (cut q a t)
/-- Specialization map to the selected plane fibre. -/
abbrev project (q a t : ℂ) : Track (finalPlane q a) q →ₐ[ℂ] Port q a t :=
  specialize (cut q a t)
/-- Specialized radial coordinate in the translated fibre. -/
abbrev g (q a t : ℂ) := project q a t (Pencil.sheetAt q a).g
/-- Specialized first matrix in the translated fibre. -/
abbrev F (q a t : ℂ) (i j : G) := project q a t ((Pencil.sheetAt q a).F i j)
/-- Specialized second matrix in the translated fibre. -/
abbrev H (q a t : ℂ) (i j : G) := project q a t ((Pencil.sheetAt q a).H i j)

theorem param (q a t : ℂ) :
    project q a t (Pencil.sheetAt q a).s = algebraMap ℂ (Port q a t) t :=
  FibreBasis.translated_read _ _

theorem projected (q a t : ℂ) : reference (F q a t) (finalPlane q a).coeff = 1 := by
  have h := congrArg (project q a t) (moving_section (finalPlane q a) q)
  rw [read_ref,map_one] at h
  exact h

/-- The radial unit is required only where a particular nonzero
    coefficient U survives. No claim about every panel-open fibre. -/
theorem radial_unit (q a : ℂ) {U : Param} {B : Track (finalPlane q a) q}
    (div : ev (Pencil.sheetAt q a).s U = (Pencil.sheetAt q a).g * B)
    (live : ev t U ≠ 0) :
    ∃ c : Port q a t, c * g q a t = 1 := by
  let E := algebraMap ℂ (Port q a t)
  have h : E (ev t U) = g q a t * project q a t B := by
    have e := congrArg (specialize (cut q a t)) div
    rw [FibreBasis.move_eval (s := (Pencil.sheetAt q a).s) (z := cut q a t)
      (t := t) (param q a t) U,map_mul] at e
    exact e
  refine ⟨E ((ev t U)⁻¹) * project q a t B,?_⟩
  rw [mul_assoc,mul_comm (project q a t B),← h,← map_mul,inv_mul_cancel₀ live,map_one]

theorem port_fixed (p : Port q a t →ₐ[ℂ] Port q a t)
    (fixed_g : p (g q a t) = g q a t)
    (fixed_F : ∀ i j, p (F q a t i j) = F q a t i j)
    (fixed_H : ∀ i j, p (H q a t i j) = H q a t i j)
    (z : Port q a t) : p z = z := by
  let π := project q a t
  have hs : p (π (Pencil.sheetAt q a).s) = π (Pencil.sheetAt q a).s := by
    rw [show π (Pencil.sheetAt q a).s = algebraMap ℂ (Port q a t) t from param q a t,
      p.commutes]
  have all := Pencil.same_track (q := q) (a := a) (u := p.comp π) (r := π)
    hs fixed_g fixed_F fixed_H (repSpecial (cut q a t) z)
  change p (specialize (cut q a t) (repSpecial (cut q a t) z)) =
    specialize (cut q a t) (repSpecial (cut q a t) z) at all
  rwa [repSpecial_eq] at all

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
