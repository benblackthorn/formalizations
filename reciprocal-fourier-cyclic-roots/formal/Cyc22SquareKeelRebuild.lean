module

public import Cyc22SquareKeelEliminate

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem rebuild {q : ℂ} (hq : IsPrimitiveRoot q 22) {i j a b c d : Key}
    (ij : i≠j) (ab : a≠b) (G K : Key → ℂ)
    (h : test (another q i) (another q j) G K a b c d=0) :
    admits q {a,b,c,d} {i,j} G K := by
  let U := another q i
  let V := another q j
  let D := wheel U V a b
  have nz : D≠0 := wave_pivot hq ij ab
  change test U V G K a b c d=0 at h
  unfold test at h
  obtain ⟨α,β,k,ec,ed⟩ := wheel_kernel.mp h
  let F : Key → ℂ := fun z => α*G z+β*K z
  let w : Key → ℂ := fun x => if x=i then V a*F b-V b*F a else U b*F a-U a*F b
  refine ⟨D*α,D*β,w,k.imp (mul_ne_zero nz) (mul_ne_zero nz),?_⟩
  intro z hz
  rw [at_two q w ij]
  have wi : w i = V a*F b-V b*F a := ite_eq_left rfl
  have wj : w j = U b*F a-U a*F b := ite_eq_right (Ne.symm ij)
  rw [wi,wj]
  refine (leg_extension U V G K a b z α β).trans ?_
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · rw [(test_blind U V G _ _).1,(test_blind U V K _ _).1]; ring
  · rw [(test_blind U V G _ _).2,(test_blind U V K _ _).2]; ring
  · exact ec
  · exact ed

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
