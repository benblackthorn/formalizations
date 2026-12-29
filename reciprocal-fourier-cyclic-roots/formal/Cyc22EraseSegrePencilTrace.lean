module

public import Cyc22EraseSegrePencilScale

public section

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Pencil
open scoped BigOperators Classical
noncomputable section

variable {q a : ℂ} {R : Type} [CommRing R] [Algebra ℂ R]

theorem sheet_normalized (q a : ℂ) :
    reference (sheetAt q a).F (finalPlane q a).coeff = 1 := by
  let d := finalPlane q a
  let φ := toClosure (d.family q).g
  have eqn : reference (d.family q).F d.coeff = 1 := sub_eq_zero.mp (d.zero q .normalize)
  have h := congrArg φ eqn
  rw [read_ref,map_one] at h
  exact h

theorem same_track {u r : Track (finalPlane q a) q →ₐ[ℂ] R}
    (hs : u (sheetAt q a).s = r (sheetAt q a).s)
    (hg : u (sheetAt q a).g = r (sheetAt q a).g)
    (hF : ∀ i j, u ((sheetAt q a).F i j) = r ((sheetAt q a).F i j))
    (hH : ∀ i j, u ((sheetAt q a).H i j) = r ((sheetAt q a).H i j))
    (x : Track (finalPlane q a) q) : u x = r x := by
  let d := finalPlane q a
  let e := (toClosure (d.family q).g).comp (d.intoRaw q)
  have letters (i : Letter) : u (e (MvPolynomial.X i)) = r (e (MvPolynomial.X i)) := by
    cases i with
    | param => exact hs
    | radial => exact hg
    | time i j => exact hF i j
    | freq i j => exact hH i j
  obtain ⟨y,hy⟩ := covers (d.family q).g x
  obtain ⟨P,hP⟩ := Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) (d.relations q) y
  have h : e P = x := (congrArg (toClosure (d.family q).g) hP).trans hy
  rw [← h]
  clear h hP hy x y
  induction P using MvPolynomial.induction_on with
  | C b =>
    change u (e (algebraMap ℂ _ b)) = r (e (algebraMap ℂ _ b))
    rw [e.commutes,u.commutes,r.commutes]
  | add P Q i j => rw [map_add,map_add,map_add,i,j]
  | mul_X P k i => rw [map_mul,map_mul,map_mul,i,letters]

end
end Plane.Interior.Spread.Pencil
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
