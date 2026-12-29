module

public import Cyc22EraseSplitKernel7

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- Divide the seven-degree interpolant by the monic cubic of
   the three missing nodes. Vanishing of the actual remainder at
   three distinct keys is checked without a polynomial API. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
open scoped BigOperators Classical
open Dyad

theorem quadratic {a b c u v w : F} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : u*a^2+v*a+w=0) (hb : u*b^2+v*b+w=0) (hc : u*c^2+v*c+w=0) :
    u=0 ∧ v=0 ∧ w=0 := by
  have row (t : F) (ne : a ≠ t) (ht : u*t^2+v*t+w=0) : u*(a+t)+v = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    calc
      _ = (u*a^2+v*a+w) - (u*t^2+v*t+w) := by ring
      _ = _ := by rw [ha,ht]; ring
  have eb := row b ab hb
  have ec := row c ac hc
  have eu : u = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr bc)
    calc
      _ = (u*(a+b)+v) - (u*(a+c)+v) := by ring
      _ = _ := by rw [eb,ec]; ring
  have ev : v = 0 := by simpa [eu] using eb
  exact ⟨eu,ev,by simpa [eu,ev] using ha⟩

/-- Polynomial of degree at most seven with descending coefficients three through ten. -/
@[expose] def seven (c : ℕ → F) (x : F) :=
  c 3*x^7 + c 4*x^6 + c 5*x^5 + c 6*x^4 + c 7*x^3 + c 8*x^2 + c 9*x + c 10

/-- Evaluation of a polynomial of degree at most four in descending coefficient order. -/
@[expose] def panel (p u v w z x : F) := p*x^4 + u*x^3 + v*x^2 + w*x + z

theorem divide (c : ℕ → F) (A B h m n : F)
    (hm : h ≠ m) (hn : h ≠ n) (mn : m ≠ n)
    (hh : H A B h = 0) (mh : H A B m = 0) (nh : H A B n = 0)
    (cuts : ∀ x, seven c x = 0 ∨ seven c x = -H A B x) :
    ∃ u v w z : F, ∀ x : F, seven c x = H A B x * panel (c 3) u v w z x := by
  let p := c 3
  let u := c 4
  let v := c 5 - A*p
  let w := c 6 - A*u - B*p
  let z := c 7 - A*v - B*u
  let a := c 8 - A*w - B*v
  let b := c 9 - A*z - B*w
  let r := c 10 - B*z
  have form (x : F) :
      seven c x = H A B x * panel p u v w z x + (a*x^2+b*x+r) := by
    simp only [seven,H,panel,p,u,v,w,z,a,b,r]
    ring
  have at_zero (x : F) (hx : H A B x = 0) : a*x^2+b*x+r=0 := by
    have e := cuts x
    rw [form,hx] at e
    simpa using e
  obtain ⟨e0,e1,e2⟩ := quadratic hm hn mn (at_zero h hh) (at_zero m mh) (at_zero n nh)
  refine ⟨u,v,w,z,?_⟩
  intro x
  simpa only [e0,e1,e2,zero_mul,add_zero] using form x

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
end
