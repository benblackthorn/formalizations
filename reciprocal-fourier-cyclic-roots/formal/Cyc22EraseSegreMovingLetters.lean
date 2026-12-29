module

public import Cyc22EraseSegreFreeCarry

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a : ℂ} {m : SegreFamily q R}

theorem frequency_letter (hq : IsPrimitiveRoot q 22) (i j : G) :
    Level m.s (entries m) 1 (m.H i j) := by
  rw [← of_annihilator hq (m.F i) (m.H i) (m.annihilate i) j,backward]
  apply Level.times
  exact Level.sum m.s (entries m) 1
    (fun l => algebraMap ℂ R (phase q (-l) j) * m.F i l)
    (fun l => Level.times _ (Level.slot _ _ (i,l))) Finset.univ

/-- The frequency side has no charge deformation. Its zeroth column
    expresses the radial letter without division by a parameter. -/
theorem radial_letter (hq : IsPrimitiveRoot q 22) (hn : m.ν 0 = 0) :
    Level m.s (entries m) 1 m.g := by
  have eqn := m.freq 0
  rw [hn,map_zero,mul_zero,add_zero,mul_neg,mul_one] at eqn
  have lin : Level m.s (entries m) 1 (fwd q (fun i => m.H i 0) 0) :=
    Level.sum m.s (entries m) 1 (fun i => algebraMap ℂ R (phase q 0 i) * m.H i 0)
      (fun i => Level.times _ (frequency_letter (m := m) hq i 0)) Finset.univ
  have h := Level.times (-1) lin
  rwa [eqn,map_neg,map_one,neg_mul,one_mul,neg_neg] at h

theorem moving_letter (hq : IsPrimitiveRoot q 22) (a : ℂ) (l : Letter) :
    let d := finalPlane q a
    let M := d.moving q
    Level M.s (entries M) 1 (takeWord d q (MvPolynomial.X l)) := by
  let M := (finalPlane q a).moving q
  cases l with
  | param => exact (Level.param M.s (entries M)).weak (Nat.zero_le 1)
  | radial => exact radial_letter (m := M) hq rfl
  | time i j => exact Level.slot M.s (entries M) (i,j)
  | freq i j => exact frequency_letter (m := M) hq i j

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
