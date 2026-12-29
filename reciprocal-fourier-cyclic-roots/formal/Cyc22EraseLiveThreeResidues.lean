module

import Cyc22EraseLiveArm
public import Cyc22EraseLiveThreeFilter

public section

/- One integer character rule includes the overlapping slot. No sign
   matrix is evaluated at an untracked conjugate root. -/
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
  renaming chi_zero → axis_zero
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Half
open scoped BigOperators Classical
open Split.Dyad
open First (Packet flat value dot)

/-- Nonzero squares modulo eleven used for the half configuration. -/
@[expose] def squares : Finset Axis := {1,3,4,5,9}
/-- Quadratic sign with value zero at the origin. -/
@[expose] def sign (z : Axis) : ℤ := if z = 0 then 0 else if z ∈ squares then 1 else -1
/-- Affine image of the nonzero squares. -/
@[expose] def arc (c d : Axis) := squares.image (fun x => c+d*x)
/-- Evaluation of the quadratic sign packet at the given wave. -/
@[expose] def tau (q : ℂ) := value q sign

/-- Integer scalar weighting of a half-configuration packet. -/
@[expose] def weighted (z : ℤ) (a : Packet) : Packet := fun k => z*a k
/-- Eleven at the origin and zero elsewhere. -/
@[expose] def hit0 (x : Axis) : ℤ := if x=0 then 11 else 0

/-- Corrected sum of point masses at the products with nonzero squares. -/
@[expose] def trail (x : Axis) : Packet :=
  weighted 2 (gather squares (fun y => dot (x*y))) - weighted (hit0 x) (dot 0) -
    weighted (sign x) sign + dot 0

theorem trail_flat : ∀ x : Axis, flat (trail x) := by unfold flat; decide

variable {q : ℂ}

private theorem read_weighted (q : ℂ) (n : ℤ) (a : Packet) :
    value q (weighted n a) = (n : ℂ) * value q a := scale q n a

theorem cost (hq : IsPrimitiveRoot q 22) (x : Axis) :
    2*(∑ y ∈ squares, chi q (x*y)) - (hit0 x : ℂ) = (sign x : ℂ) * tau q - 1 := by
  have h := (First.value_zero hq _).mpr (trail_flat x)
  simp only [trail,read_weighted,add,sub,together,single,axis_zero,mul_one] at h
  rw [show ((2:ℤ):ℂ) = 2 by norm_num] at h
  unfold tau
  calc
    _ = (sign x : ℂ) * value q sign - 1 +
        (2*(∑ y ∈ squares, chi q (x*y)) - (hit0 x : ℂ) - (sign x : ℂ)*value q sign + 1) := by ring
    _ = _ := by rw [h,add_zero]

theorem no_rational (hq : IsPrimitiveRoot q 22) {u v : ℤ}
    (e : (u:ℂ)*tau q = v) : v = 0 := by
  have z : value q (weighted u sign - weighted v (dot 0)) = 0 := by
    simp only [read_weighted,sub,single,axis_zero,mul_one]
    exact sub_eq_zero.mpr e
  have d := (First.value_zero hq _).mp z
  have p := d 1
  have n := d 2
  change u*sign 1 - v*dot 0 1 = u*sign 0 - v*dot 0 0 at p
  change u*sign 2 - v*dot 0 2 = u*sign 0 - v*dot 0 0 at n
  rw [show sign 1 = 1 by decide,show sign 0 = 0 by decide,
      show dot 0 1 = 0 by decide,show dot 0 0 = 1 by decide] at p
  rw [show sign 2 = -1 by decide,show sign 0 = 0 by decide,
      show dot 0 2 = 0 by decide,show dot 0 0 = 1 by decide] at n
  simp only [mul_neg,mul_one,mul_zero] at p n
  linarith only [p,n]

theorem tau_ne (hq : IsPrimitiveRoot q 22) : tau q ≠ 0 := by
  intro h
  have z := (First.value_zero hq sign).mp h 1
  exact (show sign 1 ≠ sign 0 by decide) z

theorem three_powers (hq : IsPrimitiveRoot q 22) {s : Triad} (st : Separate s)
    {a b c : ℤ} (e : (a:ℂ)*chi q (-s.1) + (b:ℂ)*chi q (-s.2.1) +
      (c:ℂ)*chi q (-s.2.2) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let f := weighted a (dot (-s.1)) + weighted b (dot (-s.2.1)) + weighted c (dot (-s.2.2))
  have h : value q f = 0 := by
    simp only [f,add,read_weighted,single]
    exact e
  have d := (First.value_zero hq f).mp h
  have all : ∀ x y z : Axis, ∃ j : Axis, j ≠ x ∧ j ≠ y ∧ j ≠ z := by decide
  obtain ⟨j,jx,jy,jz⟩ := all (-s.1) (-s.2.1) (-s.2.2)
  have zero : f j = 0 := by simp [f,weighted,dot,jx,jy,jz]
  have kill (x : Axis) : f x = 0 := (d x).trans ((d j).symm.trans zero)
  exact ⟨by simpa [f,weighted,dot,st.1,st.2.1] using kill (-s.1),
    by simpa [f,weighted,dot,Ne.symm st.1,st.2.2] using kill (-s.2.1),
    by simpa [f,weighted,dot,Ne.symm st.2.1,Ne.symm st.2.2] using kill (-s.2.2)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Half
end
