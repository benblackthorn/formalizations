module

public import Cyc22EraseSplitDivision

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- Normalize by twice the nonzero quartic coefficient. The
   proportionality is derived from the same interpolation on F;
   no pointwise square-root or arbitrary complex lift is chosen. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
open scoped BigOperators Classical
open Dyad

theorem normalized (A B p u v w z : F) (np : p ≠ 0)
    (cuts : ∀ x, H A B x * panel p u v w z x = 0 ∨
      H A B x * panel p u v w z x = -H A B x) : A=0 ∧ B=0 := by
  let t := 2*p
  have nz : t ≠ 0 := mul_ne_zero (by decide) np
  let R (x : F) := x^4 + (2*u/t)*x^3 + (2*v/t)*x^2 + (2*w/t)*x + (2*z+1)/t
  have scale (x : F) : R x*t = 2*panel p u v w z x + 1 := by
    calc
      _ = x^4*t + (2*u/t*t)*x^3 + (2*v/t*t)*x^2 + (2*w/t*t)*x + (2*z+1)/t*t := by
        unfold R
        ring
      _ = _ := by
        rw [div_mul_cancel₀ (2*u) nz,div_mul_cancel₀ (2*v) nz,
          div_mul_cancel₀ (2*w) nz,div_mul_cancel₀ (2*z+1) nz]
        unfold t panel
        ring
  apply gap A B (2*u/t) (2*v/t) (2*w/t) ((2*z+1)/t) (1/t^2)
  intro x
  change H A B x * ((R x)^2 - 1/t^2) = 0
  have product : H A B x * panel p u v w z x * (panel p u v w z x + 1) = 0 := by
    rcases cuts x with e | e
    · rw [e,zero_mul]
    · rw [e,neg_mul,mul_add,e]; ring
  apply mul_right_cancel₀ (pow_ne_zero 2 nz)
  calc
    _ = H A B x * ((R x*t)^2 - 1/t^2*t^2) := by ring
    _ = 4 * (H A B x * panel p u v w z x * (panel p u v w z x + 1)) := by
      rw [scale,div_mul_cancel₀ _ (pow_ne_zero 2 nz)]
      ring
    _ = _ := by rw [product]; ring

theorem quartic_test {P : Finset F} {a : F → F} {A B h m n : F}
    (hm : h ≠ m) (hn : h ≠ n) (mn : m ≠ n)
    (hh : H A B h = 0) (mh : H A B m = 0) (nh : H A B n = 0)
    (card : P.card = 4) (inj : Function.Injective a)
    (nz : ∀ j ∈ P, H A B (a j) ≠ 0)
    (z0 : coeff P a A B 0 = 0) (z1 : coeff P a A B 1 = 0)
    (z2 : coeff P a A B 2 = 0) : False := by
  let c := coeff P a A B
  have cuts (x : F) : seven c x = 0 ∨ seven c x = -H A B x := by
    have e : interp P a A B x = seven c x := expansion z0 z1 z2 x
    rw [← e]
    exact at_key inj z0 x
  obtain ⟨u,v,w,z,form⟩ := divide c A B h m n hm hn mn hh mh nh cuts
  have np : c 3 ≠ 0 := fourth_node card inj nz z0 z1 z2
  obtain ⟨e,f⟩ := normalized A B (c 3) u v w z np (by
    intro x
    rw [← form]
    exact cuts x)
  have hzero : h=0 := by
    by_contra bad
    apply pow_ne_zero 3 bad
    simpa [H,e,f] using hh
  have mzero : m=0 := by
    by_contra bad
    apply pow_ne_zero 3 bad
    simpa [H,e,f] using mh
  exact hm (hzero.trans mzero.symm)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
end
