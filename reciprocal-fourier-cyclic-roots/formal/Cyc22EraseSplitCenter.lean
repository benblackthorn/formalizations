module

public import Cyc22EraseSplitQuadratic

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- Apply the centered quartic test to the original three omitted
   keys h,m,n, with moments measured at j−h, not at j alone. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
open scoped BigOperators Classical
open Dyad

/-- Moment about a base point with the two specified roots as weights. -/
@[expose] def rawMoment (P : Finset F) (h m n : F) (l : ℕ) :=
  ∑ j ∈ P, (j-m)*(j-n)*(j-h)^l

theorem centered {P : Finset F} {h m n : F}
    (card : P.card = 4) (hm : h ≠ m) (hn : h ≠ n) (mn : m ≠ n)
    (away : ∀ j ∈ P, j ≠ h ∧ j ≠ m ∧ j ≠ n)
    (r1 : rawMoment P h m n 1 = 0) (r2 : rawMoment P h m n 2 = 0)
    (r3 : rawMoment P h m n 3 = 0) : False := by
  let t := (h+m+n)/3
  let a := fun j : F => j-t
  let A := a h*a m + a h*a n + a m*a n
  let B := -(a h*a m*a n)
  have sum : a h+a m+a n = 0 := by
    have e : t*3 = h+m+n := div_mul_cancel₀ _ (by decide)
    calc
      _ = h+m+n - t*3 := by unfold a; ring
      _ = _ := by rw [e,sub_self]
  have spl (j : F) : H A B (a j) = (j-m)*(j-n)*(j-h) := by
    calc
      _ = H A B (a j) - (a h+a m+a n)*(a j)^2 := by rw [sum]; ring
      _ = _ := by simp only [H,A,B,a]; ring
  have inj : Function.Injective a := by
    intro i j e
    calc
      i = a i + t := by unfold a; ring
      _ = j := by rw [e]; unfold a; ring
  have nz (j : F) (hj : j ∈ P) : H A B (a j) ≠ 0 := by
    obtain ⟨jh,jm,jn⟩ := away j hj
    rw [spl]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr jm) (sub_ne_zero.mpr jn))
      (sub_ne_zero.mpr jh)
  have z0 : coeff P a A B 0 = 0 := by
    simpa only [coeff,spl,pow_zero,mul_one] using
      (show (∑ j ∈ P, (j-m)*(j-n)*(j-h)) = 0 by simpa [rawMoment] using r1)
  have z1 : coeff P a A B 1 = 0 := by
    calc
      _ = rawMoment P h m n 2 + a h*rawMoment P h m n 1 := by
        unfold coeff rawMoment
        rw [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [spl]
        unfold a
        ring
      _ = 0 := by rw [r1,r2]; ring
  have z2 : coeff P a A B 2 = 0 := by
    calc
      _ = rawMoment P h m n 3 + (2*a h)*rawMoment P h m n 2 +
          (a h)^2*rawMoment P h m n 1 := by
        unfold coeff rawMoment
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [spl]
        unfold a
        ring
      _ = 0 := by rw [r1,r2,r3]; ring
  exact quartic_test (A := A) (B := B) (h := a h) (m := a m) (n := a n)
    (fun e => hm (inj e)) (fun e => hn (inj e)) (fun e => mn (inj e))
    (by rw [spl]; ring) (by rw [spl]; ring) (by rw [spl]; ring)
    card inj nz z0 z1 z2

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
end
