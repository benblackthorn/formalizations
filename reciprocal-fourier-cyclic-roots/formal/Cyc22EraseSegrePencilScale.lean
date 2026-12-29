module

public import Cyc22EraseSegrePencilSizes

public section

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Pencil
open scoped BigOperators Classical
noncomputable section

variable {q a : ℂ} {R : Type} [CommRing R] [Algebra ℂ R]

/-- Moving family of the final plane at the selected section shift. -/
abbrev sheetAt (q a : ℂ) := (finalPlane q a).moving q
/-- Reference linear form of the final plane on the universal pencil matrix. -/
@[expose] def window (q a : ℂ) := reference (universal q).F (finalPlane q a).coeff

theorem section_lift (π : Family q →ₐ[ℂ] R) (v : R) (hv : v * π (window q a) = 1) :
    ∃ u : Track (finalPlane q a) q →ₐ[ℂ] R,
      u (sheetAt q a).s = π (embedRaw q param) ∧ u (sheetAt q a).g = v ∧
      (∀ i j, u ((sheetAt q a).F i j) = v * π ((universal q).F i j)) ∧
      ∀ i j, u ((sheetAt q a).H i j) = v * π ((universal q).H i j) := by
  let d := finalPlane q a
  let m := rescale ((universal q).push π) v
  have ref : reference m.F d.coeff = 1 :=
    rescale_reference (m := universal q) π v d.coeff hv
  have mg : m.g = v := by
    change v * π 1 = v
    rw [map_one,mul_one]
  have reg : RegularAt m.g := by
    intro z hz
    rw [mg] at hz
    calc
      z = (v * π (window q a)) * z := by rw [hv,one_mul]
      _ = π (window q a) * (v*z) := by rw [mul_assoc,mul_left_comm]
      _ = 0 := by rw [hz,mul_zero]
  obtain ⟨B,read⟩ := raw_map (d := d) (m := m) rfl rfl ref
  have bg : B (d.family q).g = m.g := read .radial
  obtain ⟨u,eqn⟩ := kill_torsion B (d.family q).g (by rw [bg]; exact reg)
  exact ⟨u,(eqn _).trans (read .param),(eqn _).trans (bg.trans mg),
    fun i j => (eqn _).trans (read (.time i j)),
    fun i j => (eqn _).trans (read (.freq i j))⟩

end
end Plane.Interior.Spread.Pencil
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
