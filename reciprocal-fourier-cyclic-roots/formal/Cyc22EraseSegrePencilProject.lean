module

public import Cyc22EraseSegrePencilGauge

public section

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Pencil
open scoped BigOperators Classical
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a : ℂ}

theorem encode (m : SegreFamily q R) (hg : m.g = 1)
    (mu : m.μ = pivotZero.μ) (nu : m.ν = pivotZero.ν)
    (b : G → R) (hb : ∀ i, b i * charge m.s i = 1) :
    ∃ π : Family q →ₐ[ℂ] R, π (embedRaw q param) = m.s ∧
      (∀ i j, π ((universal q).F i j) = m.F i j) ∧
      ∀ i j, π ((universal q).H i j) = m.H i j := by
  obtain ⟨U,V,W,rows,F,H⟩ := extract m hg mu nu b hb
  obtain ⟨π,ps,pF,pH⟩ := lift_rows rows
  exact ⟨π,ps,fun i j => (pF i j).trans (F i j),fun i j => (pH i j).trans (H i j)⟩

theorem encode_track (r : Track (finalPlane q a) q →ₐ[ℂ] R)
    (c : R) (hc : c * r (sheetAt q a).g = 1)
    (b : G → R) (hb : ∀ i, b i * charge (r (sheetAt q a).s) i = 1) :
    ∃ π : Family q →ₐ[ℂ] R, π (embedRaw q param) = r (sheetAt q a).s ∧
      (∀ i j, π ((universal q).F i j) = c * r ((sheetAt q a).F i j)) ∧
      (∀ i j, π ((universal q).H i j) = c * r ((sheetAt q a).H i j)) ∧
      π (window q a) = c := by
  let m := rescale ((sheetAt q a).push r) c
  obtain ⟨π,ps,pF,pH⟩ := encode m hc rfl rfl b hb
  refine ⟨π,ps,pF,pH,?_⟩
  change (∀ i j, π ((universal q).F i j) = c * r ((sheetAt q a).F i j)) at pF
  calc
    π (window q a) = c * r (reference (sheetAt q a).F (finalPlane q a).coeff) := by
      rw [window,read_ref,read_ref,reference,reference,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [pF,mul_left_comm]
    _ = c := by rw [sheet_normalized,map_one,mul_one]

end
end Plane.Interior.Spread.Pencil
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
