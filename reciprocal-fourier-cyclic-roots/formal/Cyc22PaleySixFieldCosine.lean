module

public import Cyc22PaleySixFieldPair

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Sum of the waves at a residue and its negative. -/
@[expose] def J (q : C22ProjectiveRoot) (x : F) : ℂ := capWave q x + capWave q (-x)

theorem j_zero (q : C22ProjectiveRoot) : J q 0 = 2 := by
  rw [J,neg_zero,capWave_zero]
  ring

theorem j_nonzero (q : C22ProjectiveRoot) {x : F} (hx : x ≠ 0) : J q x - 2 ≠ 0 := by
  intro he
  have hm : capWave q x * capWave q (-x) = 1 := by
    rw [← capWave_add,add_neg_cancel,capWave_zero]
  have hv : (capWave q x - 1)^2 = 0 := by
    rw [J] at he
    linear_combination capWave q x * he - hm
  have hf := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hv)
  apply hx
  apply ZMod.val_injective 11
  apply (c22ActualCRTPrimeRoot_isPrimitiveRoot q).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact hf.trans (capWave_zero q).symm

theorem j_add (q : C22ProjectiveRoot) (x y : F) :
    J q x * J q y = J q (x+y) + J q (x-y) := by
  unfold J
  rw [show -(x+y) = -x + -y by ring,show -(x-y) = -x+y by ring,
    show x-y = x + -y by ring]
  simp only [capWave_add]
  ring

/-- Combination of even wave sums at the first four multiples. -/
@[expose] def shapeH (q : C22ProjectiveRoot) (x : F) : ℂ :=
  J q (4*x)+2*J q (3*x)+2*J q (2*x)+2*J q x+2

theorem cosine_factor (q : C22ProjectiveRoot) (x : F) :
    J q (5*x)-J q (3*x) = (J q x-2)*shapeH q x := by
  have h₁ := j_add q x x
  have h₂ := j_add q (2*x) x
  have h₃ := j_add q (3*x) x
  have h₄ := j_add q (4*x) x
  rw [show x+x = 2*x by ring,sub_self,j_zero] at h₁
  rw [show 2*x+x = 3*x by ring,show 2*x-x = x by ring] at h₂
  rw [show 3*x+x = 4*x by ring,show 3*x-x = 2*x by ring] at h₃
  rw [show 4*x+x = 5*x by ring,show 4*x-x = 3*x by ring] at h₄
  rw [shapeH]
  linear_combination -h₄ - 2*h₃ - 2*h₂ - 2*h₁

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
