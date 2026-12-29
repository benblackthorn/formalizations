module

public import Cyc22IntegralModulate
public import Cyc22PlaneCharge

/-! Moving the omitted key to zero does not change the primitive q, parity or row support. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Multiply at the physical row by its positive character at h. -/
@[expose] noncomputable def shift :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.IntegralJet.modulate

theorem shift_read (q : C22ProjectiveRoot) (h : F) (A : Signal) (t : F) :
    ft q (shift q h A) t = ft q A (t + h) := by
  rw [ft_wave, ft_wave]
  apply Finset.sum_congr rfl
  intro x _
  rw [add_mul, capWave_add]
  change A x * capWave q (h * x) * capWave q (t * x) = _
  ring

theorem shift_within (q : C22ProjectiveRoot) (h : F) {A : Signal} {X : Keys}
    (w : Within X A) : Within X (shift q h A) := by
  intro x hx
  apply w x
  intro e
  exact hx (show A x * capWave q (h * x) = 0 by rw [e, zero_mul])

theorem shift_ne (q : C22ProjectiveRoot) (h : F) {A : Signal} (nz : A ≠ 0) :
    shift q h A ≠ 0 := by
  intro e
  apply nz
  funext x
  exact (mul_eq_zero.mp (show A x * capWave q (h * x) = 0 from congrFun e x)).resolve_right
    (capWave_ne q _)

/-- The same bit as mark, read in characteristic zero. -/
@[expose] noncomputable def spin (ε : Bool) : ℂ := if ε then 1 else -1

theorem spin_ne (ε : Bool) : spin ε ≠ 0 := by cases ε <;> simp [spin]

theorem spin_square (ε : Bool) : spin ε * spin ε = 1 := by cases ε <;> simp [spin]

theorem positive_tone {ε : Bool} {x : F} (h : x ^ 5 = mark ε) :
    spin ε * signWave x = 1 := by
  cases ε
  · change x ^ 5 = -1 at h
    simp [spin, signWave, tone_minus h]
  · change x ^ 5 = 1 at h
    simp [spin, signWave, tone_plus h]

theorem negative_tone {ε : Bool} {x : F} (h : x ^ 5 = -mark ε) :
    spin ε * signWave x = -1 := by
  cases ε
  · change x ^ 5 = -(-1 : F) at h
    rw [neg_neg] at h
    simp [spin, signWave, tone_plus h]
  · change x ^ 5 = -1 at h
    simp [spin, signWave, tone_minus h]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
