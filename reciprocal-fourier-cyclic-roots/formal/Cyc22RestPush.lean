module

public import Cyc22RestChartColumns

/-! The row pushforward keeps both channels on the very same complex root. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed

attribute [local instance] primeFact

/-- Affine permutation associated with the given nonzero scale. -/
@[expose] def pushMap (c l : F) (hl : l ≠ 0) : F ≃ F where
  toFun x := c+l*x
  invFun y := (y-c)/l
  left_inv x := by
    change (c + l*x - c) / l = x
    rw [add_sub_cancel_left]
    exact (div_eq_iff hl).mpr (mul_comm _ _)
  right_inv y := by
    change c + l*((y-c)/l) = y
    rw [mul_comm l, div_mul_cancel₀ _ hl]
    ring

/-- Signal transported by the affine permutation and modulated by a wave. -/
@[expose] noncomputable def push (q : C22ProjectiveRoot)
    (k c l : F) (hl : l ≠ 0) (A : Signal) : Signal := fun x =>
  let r := (pushMap c l hl).symm x
  A r * capWave q (k*r)

theorem push_read (q : C22ProjectiveRoot) (k c l : F) (hl : l ≠ 0)
    (A : Signal) (x : F) :
    push q k c l hl A (pushMap c l hl x) = A x * capWave q (k*x) := by
  simp only [push, Equiv.symm_apply_apply]

theorem push_within (q : C22ProjectiveRoot) (k c l : F) (hl : l ≠ 0)
    {A : Signal} {U : Keys} (ha : Within U A) :
    Within (copy c l U) (push q k c l hl A) := by
  intro x hx
  obtain ⟨y, rfl⟩ := (pushMap c l hl).surjective x
  rw [push_read] at hx
  exact Finset.mem_image.mpr ⟨y, ha y (fun h => hx (by rw [h, zero_mul])), rfl⟩

theorem push_zero {q : C22ProjectiveRoot} {k c l : F} {hl : l ≠ 0}
    {A : Signal} (ha : push q k c l hl A = 0) : A = 0 := by
  funext x
  have hh := congrFun ha (pushMap c l hl x)
  rw [push_read] at hh
  exact (mul_eq_zero.mp hh).resolve_right (capWave_ne q (k*x))

theorem ft_push (q : C22ProjectiveRoot) (k c l : F) (hl : l ≠ 0)
    (A : Signal) (t : F) :
    ft q (push q k c l hl A) t = capWave q (c*t) * ft q A (k+l*t) := by
  rw [ft_wave, ft_wave, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (pushMap c l hl)
  intro x
  rw [push_read]
  change capWave q (c*t) * (A x*capWave q ((k+l*t)*x)) =
    A x*capWave q (k*x)*capWave q (t*(c+l*x))
  calc
    _ = A x*(capWave q (c*t)*capWave q ((k+l*t)*x)) := by ring
    _ = A x*(capWave q (k*x)*capWave q (t*(c+l*x))) := by
      rw [← capWave_add, ← capWave_add, show c*t+(k+l*t)*x = k*x+t*(c+l*x) by ring]
    _ = _ := by ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
