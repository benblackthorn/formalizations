module

public import ConductorDescent.Further.AtFortyFour.Moments.SignedSlice
public import ConductorDescent.Further.AtFortyFour.Fibres.Cells

/-!
# The sign tests in fibre coordinates
-/

public section

namespace ConductorDescent.FortyFour

namespace Signed

open Finset

/-- The sign at fibre `c` modulo nine. Indices one through three name the nonconstant rows. -/
@[expose]
def parity (r c : I) : ZMod 9 :=
  if r = 1 then ![1,-1,1,-1] c else if r = 2 then ![1,1,-1,-1] c
  else ![1,-1,-1,1] c

/-- The index gives a nonprincipal sign character for the chosen group of order four. -/
abbrev Character (k : Bool) (r : I) := r = 1 ∨ (k = false ∧ r ≠ 0)

theorem respects (k : Bool) (r : I) (hr : Character k r) (c d : I) :
    parity r c * parity r (plus k c d) = parity r d := by
  revert k r c d
  decide +kernel

theorem cancels (r : I) : ∑ d, parity r d = 0 := by
  revert r
  decide +kernel

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {n : ℕ}

/-- Pull the chosen character back through the chart, using separate coordinates for sites and
lags. -/
noncomputable def weight (f : Chart k G) (r : I) (hr : Character k r) : Weight G where
  site x := parity r (f.point.symm x).1
  lag t := parity r (f.lag.symm t).1
  product x t := by
    obtain ⟨⟨c,i⟩,rfl⟩ := f.point.surjective x
    obtain ⟨⟨d,j⟩,rfl⟩ := f.lag.surjective t
    rw [f.move, f.point.symm_apply_apply, f.point.symm_apply_apply, f.lag.symm_apply_apply]
    exact respects k r hr c d
  zero := by
    rw [← Equiv.sum_comp f.lag, Fintype.sum_prod_type]
    simp only [f.lag.symm_apply_apply]
    rw [sum_comm]
    simp [cancels]

theorem in_chart (f : Chart k G) (H : Higher 3 n G) (r : I) (hr : Character k r)
    (b : ZMod 3) (d : ℕ) (hd : AllowedPower n d) :
    ∑ c, ∑ j, reduce (parity r c) *
      (if (code H f c j : ZMod 3) = b then nextDigit (code H f c j) ^ d else 0) = 0 := by
  have h := signed_slice (weight f r hr) H b d hd
  rw [← Equiv.sum_comp f.point, Fintype.sum_prod_type] at h
  simp only [weight, f.point.symm_apply_apply] at h
  exact h

end Signed

end ConductorDescent.FortyFour
