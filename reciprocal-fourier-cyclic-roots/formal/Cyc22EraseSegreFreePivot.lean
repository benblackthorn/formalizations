module

public import Cyc22EraseSegreFilterWindow

public section

/- Weighted pencil: no normalization by the section until its unit is proved. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
variable {q : ℂ} {m : SegreFamily q R} {z : Index}

/-- First Segre matrix viewed as a function on the product grid. -/
abbrev entries (m : SegreFamily q R) (z : Index) := m.F z.1 z.2

theorem one_at_entry (m : SegreFamily q R) (z : Index) :
    reference m.F (coordinate z).coeff = entries m z := by
  let E := algebraMap ℂ R
  have term (y : Index) :
      E ((coordinate z).coeff y) * entries m y = if y = z then entries m y else 0 := by
    change E (if y = z then 1 else 0) * entries m y = _
    by_cases h : y = z <;> simp [h]
  change (∑ y : Index, E ((coordinate z).coeff y) * entries m y) = _
  simp only [term]; simp

theorem regular_pivot {ρ : R →ₐ[ℂ] T} (rr : RegularAt (ρ m.g))
    (mu : (coordinate z).μ = m.μ) (nu : (coordinate z).ν = m.ν)
    {v : T} (hv : v * ρ (entries m z) = 1) :
    ∃ φ : Track (coordinate z) q →ₐ[ℂ] T, ∀ l : Letter,
      φ (takeWord (coordinate z) q (MvPolynomial.X l)) =
        slots (rescale (m.push ρ) v) l := by
  let r := rescale (m.push ρ) v
  have ref : reference r.F (coordinate z).coeff = 1 :=
    rescale_reference (m := m) ρ v (coordinate z).coeff (by rw [one_at_entry]; exact hv)
  have reg : RegularAt r.g := rescale_regular (m := m.push ρ) hv rr
  obtain ⟨B,read⟩ := raw_map (d := coordinate z) (m := r) mu nu ref
  have bg : B ((coordinate z).family q).g = r.g := read .radial
  obtain ⟨φ,lifted⟩ := kill_torsion B ((coordinate z).family q).g (by rw [bg]; exact reg)
  exact ⟨φ,fun l => (lifted ((coordinate z).letters q l)).trans (read l)⟩

theorem free_pivot {ρ : R →ₐ[ℂ] T} (g : m.g = 1)
    (mu : (coordinate z).μ = m.μ) (nu : (coordinate z).ν = m.ν)
    {v : T} (hv : v * ρ (entries m z) = 1) :
    ∃ φ : Track (coordinate z) q →ₐ[ℂ] T, ∀ l : Letter,
      φ (takeWord (coordinate z) q (MvPolynomial.X l)) =
        slots (rescale (m.push ρ) v) l := by
  refine regular_pivot (m := m) (ρ := ρ) (z := z) ?_ mu nu hv
  intro y hy
  rwa [g,map_one,one_mul] at hy

theorem read_lambda {ρ : R →ₐ[ℂ] T} {v : T}
    {φ : Track (coordinate z) q →ₐ[ℂ] T}
    (read : ∀ l : Letter, φ (takeWord (coordinate z) q (MvPolynomial.X l)) =
      slots (rescale (m.push ρ) v) l)
    (c : Index → ℂ) :
    φ (reference ((coordinate z).moving q).F c) = v * ρ (reference m.F c) := by
  have prod (i j : G) : φ (((coordinate z).moving q).F i j) = v * ρ (m.F i j) :=
    read (.time i j)
  rw [read_ref,read_ref,reference,reference,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [prod,mul_left_comm]

theorem free_lambda {ρ : R →ₐ[ℂ] T} {v : T}
    {φ : Track (coordinate z) q →ₐ[ℂ] T}
    (read : ∀ l : Letter, φ (takeWord (coordinate z) q (MvPolynomial.X l)) =
      slots (rescale (m.push ρ) v) l)
    (c : Index → ℂ) (dead : reference m.F c = 0) :
    φ (reference ((coordinate z).moving q).F c) = 0 := by
  rw [read_lambda (m := m) (ρ := ρ) (v := v) read c,dead,map_zero,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
