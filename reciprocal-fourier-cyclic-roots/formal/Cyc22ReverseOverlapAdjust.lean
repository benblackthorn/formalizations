module

public import Cyc22ReverseOverlapTranslate

/-! The two recenterings keep the primitive root fixed and multiply by nonzero phases. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

/-- Row x+y in the original array becomes x with the majority-frequency shift m. -/
@[expose] noncomputable def adjust (q : C22ProjectiveRoot) (y m : F) (A : Signal) : Signal :=
  fun x => A (x + y) * phase q (x * m)

theorem adjust_within (q : C22ProjectiveRoot) (y m : F) {S : Keys} {A : Signal}
    (w : Within S A) : Within (moved y S) (adjust q y m A) := by
  intro x n
  apply translated.mpr
  apply w
  intro h
  exact n (by rw [adjust, h, zero_mul])

theorem adjust_back (q : C22ProjectiveRoot) (y m : F) (A : Signal) (x : F) :
    adjust q y m A (x - y) / phase q ((x - y) * m) = A x := by
  rw [adjust, sub_add_cancel, mul_div_cancel_right₀ _ (phase_ne q _)]

theorem adjust_zero {q : C22ProjectiveRoot} {y m : F} {A : Signal}
    (e : adjust q y m A = 0) : A = 0 := by
  funext x
  simpa only [e, Pi.zero_apply, zero_div] using (adjust_back q y m A x).symm

theorem adjust_wave (q : C22ProjectiveRoot) (y m : F) (A : Signal) (t : F) :
    ft q (adjust q y m A) t * phase q (y * (t + m)) = ft q A (t + m) := by
  rw [← Twelve.Eight.signal_link, ← Twelve.Eight.signal_link, signal, signal, Finset.sum_mul]
  calc
    _ = ∑ x : F, A (x + y) * phase q ((x + y) * (t + m)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [adjust, show (x + y) * (t + m) = x * m + x * t + y * (t + m) by ring,
        phase_add, phase_add]
      ring
    _ = _ := Equiv.sum_comp (Equiv.addRight y) (fun x : F => A x * phase q (x * (t + m)))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
